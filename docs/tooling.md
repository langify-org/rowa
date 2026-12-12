# Tooling and Execution Boundary

> 日本語: [`tooling.ja.md`](./tooling.ja.md) | Root Philosophy: [`../PHILOSOPHY.md`](../PHILOSOPHY.md) | Standard Library: [`stdlib.md`](./stdlib.md) | Verification: [`verification.md`](./verification.md)

Defines the package resolution model, host-agnostic build boundary, and effect-derived execution sandbox connecting `rowac`, `rowa`, and Nix.

## Invariant Core

### Manifest-Free Package Resolution

Resolves standard and external packages through filesystem directory layout and declarative Nix inputs rather than custom manifest or lockfile formats.

- Resolves bare module and WIT specifiers (`"std"`, `"pkg"`, `"pkg/sub"`, `"pkg/api.wit"`) uniformly against the colon-separated `ROWA_PATH` search directories (`<dir>/<spec>.rowa` or `<dir>/<spec>/mod.rowa`).
- Materializes external Flake dependencies into a self-contained `ROWA_PATH` directory via Nix (`mkRowaPath`), avoiding cross-directory symlinks rejected by WASI capability-based `openAt`.
- Shares the exact same `ROWA_PATH` resolution across `rowac`, `rowa`, `rowac lsp`, and Nix build derivations without bespoke project configuration files.

### Host-Agnostic Build Artifacts

Separates WebAssembly Component compilation strictly from host runtime selection and deployment policy.

- Restricts Nix build combinators (`rowa.lib`: `build`, `compose`, `certify`, `checkFmt`, `verify`) to producing, formally validating, and refinement-checking portable Core WebAssembly 3.0 modules and WASI 0.3 Components (`.wasm`).
- Embeds no host runtime wrappers, listen addresses, environment variables, or bind-mount paths inside build derivations, leaving operational capabilities to the target host or deployment layer.

### Compiler-Runner Split and Unhandled-Effect Sandboxing

Aligns CLI authority boundaries directly with Rowa's algebraic effect rows and emitted WIT imports.

- Segregates pure compilation and AST tooling (`packages/rowac`: `check`, `build`, `compose`, `dump-core`, `fmt`, `lsp`, `verify`) from component execution (`packages/rowa`: `run`, `serve`, `verify`) into distinct, orthogonal binaries.
- Expresses OS process handoff inside `packages/rowa` as the algebraic effect `HostExec`, discharged solely by `rowa`'s minimal generic `exec` host runtime; `rowac` (and the bootstrap seed `bootstrap/rowac.wasm`) omits `HostExec` completely, statically and physically preventing user-code or subprocess execution during compilation and editor LSP sessions.
- Derives `rowa`'s Wasmtime capability flags directly from the target `.wasm` binary's residual WIT imports (`scanComponentBinary`): capabilities closed in memory via `handle ... with` or virtualized at link time via `rowac compose` vanish from component imports and receive zero host authority (default-deny, preopening `.` rather than `/` only when `wasi:filesystem/*` remains unhandled).
- Applies the same split to specification refinement: `rowac verify` is a pure, zero-`HostExec` transformation that statically matches each `*.spec.rowa` against the public contract (arity, types, effect rows) of its sibling `*.rowa` and compiles a verification component with synthesized generators, state-machine bisimulation, and trace/fault-injection handlers; `rowa verify` executes that component on Wasmtime with zero host capabilities, and Nix `tc.verify` (`rowa.lib.<system>`) runs the same check as a sandboxed external judge. The synthesized pure verification core is itself an ordinary Rowa program subject to translation validation and differential conformance.

## Evolving Surface

Areas refined or simplified whenever real-world workflows expose friction, provided the invariant core holds.

- **CLI ergonomics**: Subcommand flags, default target discovery, and diagnostic presentation across `rowa` and `rowac`
- **Nix packaging helpers**: Portable AOT precompilation (`compileCwasm`), `mkDevShell` ergonomics, and `nix flake init -t` starter templates (`templates/`)
- **Editor and formatter heuristics**: LSP 3.17 protocol coverage in `rowac lsp` and layout heuristics in `rowac fmt`
