#!/usr/bin/env node
// bootstrap/bump_seed.mjs — Deterministic 3-stage self-host promoter:
//   bootstrap/rowac.wasm (seed) -> stage1.wasm -> stage2.wasm -> stage3.wasm
// Asserts `stage2.wasm == stage3.wasm` (SHA-256 fixed point) and updates `bootstrap/rowac.wasm`!

import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { runRowacWasm } from '../selfhost/rowac.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(__dirname, '..');
const seedPath = path.join(__dirname, 'rowac.wasm');
const shaPath = path.join(__dirname, 'SEED_SHA256');
const entrySrc = path.join(repoRoot, 'selfhost', 'main.rowa');

const sha256 = (buf) => crypto.createHash('sha256').update(buf).digest('hex');

function assertPureCoreWasm3(wasmBytes, label) {
  assert.equal(WebAssembly.validate(wasmBytes), true, `${label}: WebAssembly.validate failed`);
  const mod = new WebAssembly.Module(wasmBytes);
  for (const imp of WebAssembly.Module.imports(mod)) {
    assert.ok(imp.module.startsWith('effect:'), `${label}: non-effect import '${imp.module}.${imp.name}'`);
  }
}

const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'rowa-bump-'));
try {
  const seedBytes = fs.readFileSync(seedPath);
  assertPureCoreWasm3(seedBytes, 'seed');

  const s1Path = path.join(tmpDir, 'stage1.wasm');
  const s2Path = path.join(tmpDir, 'stage2.wasm');
  const s3Path = path.join(tmpDir, 'stage3.wasm');

  const t1 = performance.now();
  const r1 = runRowacWasm(seedBytes, { mode: 'build', inputPath: entrySrc, outputPath: s1Path, silent: true });
  assert.equal(r1.code, 0, `seed -> stage1 failed:\n${r1.errors.join('\n')}`);
  const s1Bytes = fs.readFileSync(s1Path);
  assertPureCoreWasm3(s1Bytes, 'stage1.wasm');
  const dt1 = Math.round(performance.now() - t1);

  const t2 = performance.now();
  const r2 = runRowacWasm(s1Bytes, { mode: 'build', inputPath: entrySrc, outputPath: s2Path, silent: true });
  assert.equal(r2.code, 0, `stage1 -> stage2 failed:\n${r2.errors.join('\n')}`);
  const s2Bytes = fs.readFileSync(s2Path);
  assertPureCoreWasm3(s2Bytes, 'stage2.wasm');
  const dt2 = Math.round(performance.now() - t2);

  const t3 = performance.now();
  const r3 = runRowacWasm(s2Bytes, { mode: 'build', inputPath: entrySrc, outputPath: s3Path, silent: true });
  assert.equal(r3.code, 0, `stage2 -> stage3 failed:\n${r3.errors.join('\n')}`);
  const s3Bytes = fs.readFileSync(s3Path);
  assertPureCoreWasm3(s3Bytes, 'stage3.wasm');
  const dt3 = Math.round(performance.now() - t3);

  assert.equal(Buffer.compare(s2Bytes, s3Bytes), 0, 'Fixed-point failure: stage2.wasm != stage3.wasm');

  const newSha = sha256(s2Bytes);
  fs.writeFileSync(seedPath, s2Bytes);
  fs.writeFileSync(shaPath, `${newSha}  rowac.wasm (${s2Bytes.length} bytes)\n`);

  console.log(`✓ stage1: ${s1Bytes.length} B (${dt1} ms)`);
  console.log(`✓ stage2: ${s2Bytes.length} B (${dt2} ms)  sha256=${newSha}`);
  console.log(`✓ stage3: ${s3Bytes.length} B (${dt3} ms)  sha256=${sha256(s3Bytes)}`);
  console.log(`✓ Fixed point verified (stage2 == stage3) -> updated bootstrap/rowac.wasm`);
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
