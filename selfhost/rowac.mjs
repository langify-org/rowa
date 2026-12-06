#!/usr/bin/env node
// selfhost/rowac.mjs — Minimal WASI-style host adapter for the self-hosted Pure Core Wasm 3.0 compiler (`rowac.wasm`).
// Zero non-standard WebAssembly flags (`new WebAssembly.Module(wasmBytes)`).

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const defaultStdDir = process.env.ROWA_STD_DIR || path.resolve(__dirname, '..', 'std');

const dec = new TextDecoder();
const enc = new TextEncoder();

export function runRowacWasm(
  compilerWasmBytes,
  { mode, inputPath, outputPath = '', stdDir = defaultStdDir, silent = false }
) {
  const mod = new WebAssembly.Module(compilerWasmBytes);
  let inst;

  const readBytes = (ref) => {
    const len = inst.exports.__rowa_bytes_len(ref);
    const out = new Uint8Array(len);
    for (let i = 0; i < len; i++) out[i] = inst.exports.__rowa_bytes_get(ref, i);
    return out;
  };

  const writeBytes = (u8) => {
    const ref = inst.exports.__rowa_bytes_new(u8.length);
    for (let i = 0; i < u8.length; i++) inst.exports.__rowa_bytes_set(ref, i, u8[i]);
    return ref;
  };

  const readStr = (ref) => dec.decode(readBytes(ref));
  const writeStr = (s) => writeBytes(enc.encode(String(s)));

  const logs = [];
  const errors = [];

  inst = new WebAssembly.Instance(mod, {
    'effect:Cli': {
      mode: () => writeStr(mode),
      inputPath: () => writeStr(inputPath),
      outputPath: () => writeStr(outputPath),
      stdDir: () => writeStr(stdDir),
    },
    'effect:Fs': {
      readFile: (pathRef) => {
        const p = readStr(pathRef);
        if (!fs.existsSync(p)) {
          throw new Error(`file not found: ${p}`);
        }
        return writeStr(fs.readFileSync(p, 'utf8'));
      },
      writeBytes: (pathRef, bytesRef) => {
        fs.writeFileSync(readStr(pathRef), readBytes(bytesRef));
        return 0;
      },
    },
    'effect:Console': {
      log: (msgRef) => {
        const m = readStr(msgRef);
        logs.push(m);
        if (!silent) console.log(m);
        return 0;
      },
      error: (msgRef) => {
        const m = readStr(msgRef);
        errors.push(m);
        if (!silent) console.error(m);
        return 0;
      },
    },
  });

  const code = inst.exports.main();
  return { code, logs, errors };
}

if (import.meta.url === `file://${process.argv[1]}`) {
  const args = process.argv.slice(2);
  let wasmPath = process.env.ROWAC_WASM || path.resolve(__dirname, '..', 'bootstrap', 'rowac.wasm');
  let idx = 0;
  if (args[0] === '--wasm') {
    wasmPath = args[1];
    idx = 2;
  }
  const mode = args[idx];
  const inputPath = args[idx + 1];
  let outputPath = '';
  if (mode === 'build') {
    outputPath = args[idx + 2] === '-o' ? args[idx + 3] : inputPath.replace(/\.rowa$/, '.wasm');
  }
  if (!mode || !inputPath) {
    console.error('Usage: node selfhost/rowac.mjs [--wasm rowac.wasm] <check|build> <file.rowa> [-o out.wasm]');
    process.exit(1);
  }
  const wasmBytes = fs.readFileSync(wasmPath);
  const { code } = runRowacWasm(wasmBytes, { mode, inputPath, outputPath });
  process.exit(code);
}
