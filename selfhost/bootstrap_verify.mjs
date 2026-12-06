#!/usr/bin/env node
// selfhost/bootstrap_verify.mjs — Automated Stage 1 -> Stage 2 -> Stage 3 Bootstrap Fixed-Point & E2E Verifier!

import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import { runRowacWasm } from './rowac.mjs';

const dec = new TextDecoder();
const enc = new TextEncoder();

const sha256 = (buf) => crypto.createHash('sha256').update(buf).digest('hex');

function assertPureCoreWasm3(wasmBytes, label) {
  assert.equal(WebAssembly.validate(wasmBytes), true, `${label}: WebAssembly.validate failed`);
  const mod = new WebAssembly.Module(wasmBytes);
  for (const imp of WebAssembly.Module.imports(mod)) {
    assert.ok(
      imp.module.startsWith('effect:'),
      `${label}: forbidden non-standard import '${imp.module}.${imp.name}' (must only import effect:* host capabilities)`
    );
  }
}

function instantiatePureApp(wasmBytes) {
  assertPureCoreWasm3(wasmBytes, 'app');
  const mod = new WebAssembly.Module(wasmBytes);
  const inst = new WebAssembly.Instance(mod, {});
  const readStr = (ref) => {
    const len = inst.exports.__rowa_bytes_len(ref);
    const out = new Uint8Array(len);
    for (let i = 0; i < len; i++) out[i] = inst.exports.__rowa_bytes_get(ref, i);
    return dec.decode(out);
  };
  return { exports: inst.exports, readStr };
}

async function main() {
  const stage1Path = process.argv[2];
  const workDir = process.argv[3];
  if (!stage1Path || !workDir) {
    console.error('Usage: node selfhost/bootstrap_verify.mjs <stage1.wasm> <workdir>');
    process.exit(1);
  }

  const stage1Bytes = fs.readFileSync(stage1Path);
  assertPureCoreWasm3(stage1Bytes, 'stage1.wasm');

  const stage2Path = path.join(workDir, 'stage2.wasm');
  const stage3Path = path.join(workDir, 'stage3.wasm');

  // 1. Stage 1 -> Stage 2
  const t1 = performance.now();
  const r2 = runRowacWasm(stage1Bytes, {
    mode: 'build',
    inputPath: 'selfhost/main.rowa',
    outputPath: stage2Path,
    silent: true,
  });
  const dt2 = Math.round(performance.now() - t1);
  assert.equal(r2.code, 0, `Stage 1 -> Stage 2 failed: ${r2.errors.join('\n')}`);
  const stage2Bytes = fs.readFileSync(stage2Path);
  assertPureCoreWasm3(stage2Bytes, 'stage2.wasm');

  // 2. Stage 2 -> Stage 3
  const t2 = performance.now();
  const r3 = runRowacWasm(stage2Bytes, {
    mode: 'build',
    inputPath: 'selfhost/main.rowa',
    outputPath: stage3Path,
    silent: true,
  });
  const dt3 = Math.round(performance.now() - t2);
  assert.equal(r3.code, 0, `Stage 2 -> Stage 3 failed: ${r3.errors.join('\n')}`);
  const stage3Bytes = fs.readFileSync(stage3Path);
  assertPureCoreWasm3(stage3Bytes, 'stage3.wasm');

  const h1 = sha256(stage1Bytes);
  const h2 = sha256(stage2Bytes);
  const h3 = sha256(stage3Bytes);
  console.log(`  stage1.wasm: ${stage1Bytes.length} B  sha256=${h1}`);
  console.log(`  stage2.wasm: ${stage2Bytes.length} B  sha256=${h2} (${dt2} ms)`);
  console.log(`  stage3.wasm: ${stage3Bytes.length} B  sha256=${h3} (${dt3} ms)`);

  assert.equal(Buffer.compare(stage2Bytes, stage3Bytes), 0, 'Bootstrap fixed-point mismatch: stage2.wasm != stage3.wasm');
  assert.equal(Buffer.compare(stage1Bytes, stage2Bytes), 0, 'Stage 0 vs Self-Host codegen mismatch: stage1.wasm != stage2.wasm');
  console.log('✓ Bootstrap fixed point verified: stage1.wasm == stage2.wasm == stage3.wasm (100% bit-for-bit identical!)');

  // 3. Compile & execute E2E programs using Stage 2 (`stage2.wasm`, the self-hosted Rowa compiler!)
  const showcaseWasm = path.join(workDir, 'showcase_sh.wasm');
  assert.equal(
    runRowacWasm(stage2Bytes, { mode: 'build', inputPath: 'examples/showcase.rowa', outputPath: showcaseWasm, silent: true }).code,
    0
  );
  const sc = instantiatePureApp(fs.readFileSync(showcaseWasm));
  assert.equal(sc.readStr(sc.exports.demoRecords()), 'Hello, Alice! / Hello, Bob! / p=10');
  assert.equal(sc.readStr(sc.exports.demoEffectsOk()), 'DONE: Write rowa in Lean 4');
  assert.equal(sc.readStr(sc.exports.demoEffectsAbort()), 'ABORTED => forbidden: guest');
  assert.equal(sc.exports.demoClosuresAndRec(), 140);
  console.log('✓ Stage 2 compiled & executed examples/showcase.rowa on Pure Core Wasm 3.0');

  const edgeWasm = path.join(workDir, 'edge_sh.wasm');
  assert.equal(
    runRowacWasm(stage2Bytes, { mode: 'build', inputPath: 'tests/edge_cases.rowa', outputPath: edgeWasm, silent: true }).code,
    0
  );
  const ec = instantiatePureApp(fs.readFileSync(edgeWasm));
  assert.equal(ec.exports.testHigherOrderEffect(), 45);
  assert.equal(ec.exports.testMiddlewareForwarding(), 73);
  assert.equal(ec.readStr(ec.exports.testPolyAbort()), 'answer=42|E:bad int|E:bad str');
  assert.equal(ec.exports.testOpenVariant(), 38);
  console.log('✓ Stage 2 compiled & executed tests/edge_cases.rowa on Pure Core Wasm 3.0');

  // 4. Multi-module + Async JSPI webapp compiled by Stage 2!
  const webappWasm = path.join(workDir, 'webapp_sh.wasm');
  assert.equal(
    runRowacWasm(stage2Bytes, { mode: 'build', inputPath: 'examples/webapp/app.rowa', outputPath: webappWasm, silent: true }).code,
    0
  );
  const webappBytes = fs.readFileSync(webappWasm);
  assertPureCoreWasm3(webappBytes, 'webapp_sh.wasm');
  const hostHandlers = (await import(pathToFileURL(path.resolve('examples/webapp/host.mjs')).href)).default;
  const webMod = new WebAssembly.Module(webappBytes);
  let webInst;
  const readWebStr = (ref) => {
    const len = webInst.exports.__rowa_bytes_len(ref);
    const out = new Uint8Array(len);
    for (let i = 0; i < len; i++) out[i] = webInst.exports.__rowa_bytes_get(ref, i);
    return dec.decode(out);
  };
  const writeWebStr = (s) => {
    const u8 = enc.encode(String(s));
    const ref = webInst.exports.__rowa_bytes_new(u8.length);
    for (let i = 0; i < u8.length; i++) webInst.exports.__rowa_bytes_set(ref, i, u8[i]);
    return ref;
  };
  webInst = new WebAssembly.Instance(webMod, {
    'effect:Fetch': {
      get: new WebAssembly.Suspending(async (urlRef) => writeWebStr(await hostHandlers.Fetch.get(readWebStr(urlRef)))),
    },
    'effect:Dom': {
      create: (tagRef) => hostHandlers.Dom.create(readWebStr(tagRef)),
      setText: (el, txtRef) => { hostHandlers.Dom.setText(el, readWebStr(txtRef)); return 0; },
      append: (p, c) => { hostHandlers.Dom.append(p, c); return 0; },
      renderHtml: (el) => writeWebStr(hostHandlers.Dom.renderHtml(el)),
    },
  });
  const liveHtmlRef = await WebAssembly.promising(webInst.exports.renderLive)();
  assert.equal(readWebStr(liveHtmlRef), '<ul><li>[WASM]</li><li>[LEAN]</li><li>[ROWA] ★</li></ul>');
  assert.equal(readWebStr(webInst.exports.testOfflineMock()), 'mock:/items/alpha, mock:/items/beta');
  console.log('✓ Stage 2 compiled & executed multi-module async JSPI examples/webapp/app.rowa');
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
