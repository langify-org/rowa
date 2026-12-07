#!/usr/bin/env node
// tests/lsp_e2e.mjs — End-to-End stdio JSON-RPC 2.0 test for `./bin/rowac lsp` (`selfhost/lsp.rowa`)!

import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(__dirname, '..');
const rowacBin = path.join(repoRoot, 'bin', 'rowac');

function encodeFrame(obj) {
  const body = Buffer.from(JSON.stringify(obj), 'utf8');
  return Buffer.concat([Buffer.from(`Content-Length: ${body.length}\r\n\r\n`, 'ascii'), body]);
}

async function main() {
  const proc = spawn(process.execPath, [rowacBin, 'lsp'], {
    cwd: repoRoot,
    stdio: ['pipe', 'pipe', 'pipe'],
  });

  let stderrOut = '';
  proc.stderr.on('data', (d) => { stderrOut += d.toString('utf8'); });

  const received = [];
  const waiters = [];
  let buf = Buffer.alloc(0);

  const pushMsg = (msg) => {
    for (let i = 0; i < waiters.length; i++) {
      if (waiters[i].pred(msg)) {
        const w = waiters.splice(i, 1)[0];
        w.resolve(msg);
        return;
      }
    }
    received.push(msg);
  };

  proc.stdout.on('data', (chunk) => {
    buf = Buffer.concat([buf, chunk]);
    while (true) {
      const sep = buf.indexOf('\r\n\r\n');
      if (sep < 0) break;
      const hdr = buf.subarray(0, sep).toString('ascii');
      const m = /Content-Length:\s*(\d+)/i.exec(hdr);
      assert.ok(m, `Invalid LSP header: ${hdr}`);
      const len = Number(m[1]);
      const start = sep + 4;
      if (buf.length < start + len) break;
      const jsonStr = buf.subarray(start, start + len).toString('utf8');
      buf = buf.subarray(start + len);
      pushMsg(JSON.parse(jsonStr));
    }
  });

  const waitFor = (pred, label, timeoutMs = 10000) => {
    const idx = received.findIndex(pred);
    if (idx >= 0) {
      return Promise.resolve(received.splice(idx, 1)[0]);
    }
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        reject(new Error(`Timed out waiting for LSP message (${label}). stderr=${stderrOut}`));
      }, timeoutMs);
      waiters.push({
        pred,
        resolve: (msg) => {
          clearTimeout(timer);
          resolve(msg);
        },
      });
    });
  };

  const send = (msg) => {
    proc.stdin.write(encodeFrame(msg));
  };

  // 1. initialize + initialized
  send({ jsonrpc: '2.0', id: 1, method: 'initialize', params: { processId: null, rootUri: `file://${repoRoot}`, capabilities: {} } });
  const initResp = await waitFor((m) => m.id === 1, 'initialize');
  assert.equal(initResp.result.serverInfo.name, 'rowa-lsp');
  assert.equal(initResp.result.capabilities.hoverProvider, true);
  assert.equal(initResp.result.capabilities.definitionProvider, true);
  assert.equal(initResp.result.capabilities.documentSymbolProvider, true);
  send({ jsonrpc: '2.0', method: 'initialized', params: {} });

  // 2. didOpen with unsaved in-memory type error (never written to disk!)
  const virtualPath = path.join(repoRoot, 'tests', '__virtual_unsaved_lsp_doc.rowa');
  const virtualUri = `file://${virtualPath}`;
  const brokenSrc = [
    'import { Result } from "std/result"',
    'fn greet(u) -> String { u.name }',
    'pub fn demo() -> String {',
    '  greet({ age: 20 })',
    '}',
  ].join('\n');

  send({
    jsonrpc: '2.0',
    method: 'textDocument/didOpen',
    params: { textDocument: { uri: virtualUri, languageId: 'rowa', version: 1, text: brokenSrc } },
  });
  const diag1 = await waitFor((m) => m.method === 'textDocument/publishDiagnostics' && m.params.uri === virtualUri, 'didOpen diagnostics');
  assert.equal(diag1.params.diagnostics.length, 1);
  assert.equal(diag1.params.diagnostics[0].range.start.line, 3);
  assert.equal(diag1.params.diagnostics[0].range.start.character, 2);
  assert.match(diag1.params.diagnostics[0].message, /missing record field 'name'/);

  // 3. didChange fixing the buffer in memory with effects, tuples & std/result
  const validSrc = [
    'import { Opt } from "std/option"',
    'import { Result, tryResult } from "std/result"',
    'effect Emit {',
    '  fn emit(v: Int) -> Unit',
    '}',
    'fn helperPair(n: Int) -> (Int, String) {',
    '  Emit.emit(n)',
    '  (n * 2, "ok")',
    '}',
    'pub fn compute(x: Int) -> Result<Int, String> {',
    '  let total = x + 10',
    '  tryResult(fn() => {',
    '    let p = handle { helperPair(total) } with { Emit.emit(_) => resume(()) }',
    '    p.0',
    '  })',
    '}',
  ].join('\n');

  send({
    jsonrpc: '2.0',
    method: 'textDocument/didChange',
    params: {
      textDocument: { uri: virtualUri, version: 2 },
      contentChanges: [{ text: validSrc }],
    },
  });
  const diag2 = await waitFor((m) => m.method === 'textDocument/publishDiagnostics' && m.params.uri === virtualUri, 'didChange clean diagnostics');
  assert.deepEqual(diag2.params.diagnostics, []);

  // 4. textDocument/hover on `helperPair` (effectful signature), `total` (local binding), and `tryResult` (imported std fn)
  send({
    jsonrpc: '2.0',
    id: 2,
    method: 'textDocument/hover',
    params: { textDocument: { uri: virtualUri }, position: { line: 5, character: 5 } },
  });
  const hoverFn = await waitFor((m) => m.id === 2, 'hover helperPair');
  assert.match(hoverFn.result.contents.value, /fn helperPair\(n: Int\) -> \(Int, String\) \/ \{ Emit/);

  send({
    jsonrpc: '2.0',
    id: 3,
    method: 'textDocument/hover',
    params: { textDocument: { uri: virtualUri }, position: { line: 12, character: 34 } },
  });
  const hoverLocal = await waitFor((m) => m.id === 3, 'hover local total');
  assert.match(hoverLocal.result.contents.value, /total: Int/);

  send({
    jsonrpc: '2.0',
    id: 4,
    method: 'textDocument/hover',
    params: { textDocument: { uri: virtualUri }, position: { line: 11, character: 4 } },
  });
  const hoverStd = await waitFor((m) => m.id === 4, 'hover tryResult');
  assert.match(hoverStd.result.contents.value, /pub fn tryResult/);
  assert.match(hoverStd.result.contents.value, /Result<Int, String>/);

  // 5. textDocument/definition: same-file fn, cross-module `tryResult` in `std/result.rowa`, and `import "std/option"`
  send({
    jsonrpc: '2.0',
    id: 5,
    method: 'textDocument/definition',
    params: { textDocument: { uri: virtualUri }, position: { line: 12, character: 23 } },
  });
  const defLocalFn = await waitFor((m) => m.id === 5, 'definition helperPair');
  assert.equal(defLocalFn.result.uri, virtualUri);
  assert.equal(defLocalFn.result.range.start.line, 5);
  assert.equal(defLocalFn.result.range.start.character, 3);

  send({
    jsonrpc: '2.0',
    id: 6,
    method: 'textDocument/definition',
    params: { textDocument: { uri: virtualUri }, position: { line: 11, character: 4 } },
  });
  const defStdFn = await waitFor((m) => m.id === 6, 'definition tryResult');
  assert.equal(defStdFn.result.uri, `file://${path.join(repoRoot, 'std', 'result.rowa')}`);
  assert.ok(defStdFn.result.range.start.line > 0);

  send({
    jsonrpc: '2.0',
    id: 7,
    method: 'textDocument/definition',
    params: { textDocument: { uri: virtualUri }, position: { line: 0, character: 24 } },
  });
  const defImport = await waitFor((m) => m.id === 7, 'definition import std/option');
  assert.equal(defImport.result.uri, `file://${path.join(repoRoot, 'std', 'option.rowa')}`);

  // 6. textDocument/documentSymbol
  send({
    jsonrpc: '2.0',
    id: 8,
    method: 'textDocument/documentSymbol',
    params: { textDocument: { uri: virtualUri } },
  });
  const docSyms = await waitFor((m) => m.id === 8, 'documentSymbol');
  const symNames = docSyms.result.map((s) => s.name);
  assert.deepEqual(symNames, ['Emit', 'helperPair', 'compute']);
  assert.equal(docSyms.result[0].children[0].name, 'emit');

  // 7. shutdown + exit
  send({ jsonrpc: '2.0', id: 9, method: 'shutdown', params: null });
  const shutResp = await waitFor((m) => m.id === 9, 'shutdown');
  assert.equal(shutResp.result, null);

  const exitPromise = new Promise((resolve) => proc.on('exit', (code) => resolve(code)));
  send({ jsonrpc: '2.0', method: 'exit', params: null });
  const exitCode = await exitPromise;
  assert.equal(exitCode, 0);

  console.log('✓ Self-hosted Rowa LSP server passed initialize, diagnostics, overlay sync, hover, cross-module definition & documentSymbol E2E!');
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
