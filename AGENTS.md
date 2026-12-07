# AGENTS.md — Mandatory Engineering Rules for `langify-org/rowa`

Before designing or editing any syntax, typechecker, codegen, stdlib, or WIT feature in this repository, **read [PHILOSOPHY.md](./PHILOSOPHY.md) in full**. Those 7 laws are non-negotiable architectural invariants:

1. **Zero Ad-Hoc Syntax, FFI, or JS Runtime**:
   - Never add `?`, `async`/`await`, `yield`, `try`/`catch`, `extern fn`, or `extern effect`.
   - All external host/OS/WASI boundaries must be defined in `.wit` (`wit/deps/` or user `.wit` files) targeting **WASI 0.3 (`@0.3.0`)**.
   - Never introduce JS/Node.js glue or runtime dependencies inside the Rowa compiler (`src/`) or test suite (`tests/`).
2. **WIT ⇄ Rowa Symmetry**:
   - WIT `import interface` = Rowa `effect` (mockable with `handle ... with`).
   - WIT `export interface` = Rowa `pub impl <Interface> { ... }`.
   - WIT `result<t, e>` = Rowa `Result<t, e>` (1-to-1 value mapping).
   - No magic `main` function or `main.rowa` filename: files with a `world "..."` header (like `src/cli.rowa`) are Wasm Component roots; files without `world` are reusable Rowa modules.
3. **Single Explicit Import Syntax**:
   - Only `import { A, B as C } from "..."` is permitted (no `import "..."`, `import *`, or `import X from "..."`).
   - `world "..."` declares the component's capability & export contract without polluting lexical scope.
4. **Build, Verification & Self-Hosting Invariants**:
   - Run all commands inside `nix develop --command ...` (provides `wasmtime 51.0.0`, `wasm-tools`, and `lean4` — zero Node.js dependency).
   - Every compiler (`src/*.rowa`) or stdlib (`std/*.rowa`) milestone must verify:
     - `./bootstrap/bump_seed.sh` (`stage2.wasm == stage3.wasm` bit-for-bit SHA-256 fixed point).
     - `wasm-tools validate --features all` on emitted Wasm binaries/components.
     - Native execution on `wasmtime` (`-S p3=y -W component-model-async=y,gc=y,function-references=y,tail-call=y,exceptions=y`).
     - `./tests/run_tests.sh` and `lake build Rowa.Soundness` passing 100% cleanly.
