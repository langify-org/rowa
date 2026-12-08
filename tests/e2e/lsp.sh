#!/usr/bin/env bash
# tests/e2e/lsp.sh — Pure Bash 5 `coproc` stdio JSON-RPC 2.0 E2E test for `./bin/rowac lsp` (`src/tools/lsp.rowa`).
# Zero Node.js, Python, or external JSON tool dependencies!

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
ROWAC_BIN="$REPO_ROOT/bin/rowac"

cd "$REPO_ROOT"

coproc LSP_PROC { "$ROWAC_BIN" lsp; }
cleanup() {
  if [[ -n "${LSP_PROC_PID:-}" ]] && kill -0 "$LSP_PROC_PID" 2>/dev/null; then
    kill "$LSP_PROC_PID" 2>/dev/null || true
  fi
}
trap cleanup EXIT

send_lsp() {
  local payload="$1"
  local byte_len
  byte_len="$(LC_ALL=C printf '%s' "$payload" | wc -c | tr -d ' ')"
  printf 'Content-Length: %s\r\n\r\n%s' "$byte_len" "$payload" >&"${LSP_PROC[1]}"
}

LAST_FRAME=""
read_lsp_frame() {
  local line=""
  local content_len=""
  while IFS= read -r -t 15 line <&"${LSP_PROC[0]}"; do
    line="${line%$'\r'}"
    if [[ -z "$line" ]]; then
      break
    fi
    if [[ "$line" =~ ^[Cc]ontent-[Ll]ength:[[:space:]]*([0-9]+)$ ]]; then
      content_len="${BASH_REMATCH[1]}"
    fi
  done
  if [[ -z "$content_len" ]]; then
    echo "✗ Timed out or failed reading LSP Content-Length header" >&2
    exit 1
  fi
  LC_ALL=C IFS= read -r -t 15 -d '' -N "$content_len" LAST_FRAME <&"${LSP_PROC[0]}"
}

wait_for_match() {
  local pattern="$1"
  local label="$2"
  local tries=0
  while (( tries < 16 )); do
    read_lsp_frame
    if grep -Eq "$pattern" <<<"$LAST_FRAME"; then
      return 0
    fi
    tries=$((tries + 1))
  done
  echo "✗ Did not receive expected LSP frame ($label). Last frame: $LAST_FRAME" >&2
  exit 1
}

assert_contains() {
  local needle="$1"
  local label="$2"
  if ! grep -Fq "$needle" <<<"$LAST_FRAME"; then
    echo "✗ Assertion failed ($label): expected '$needle' in frame: $LAST_FRAME" >&2
    exit 1
  fi
}

# 1. initialize + initialized
send_lsp "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"processId\":null,\"rootUri\":\"file://${REPO_ROOT}\",\"capabilities\":{}}}"
wait_for_match '"id":[[:space:]]*1' "initialize"
assert_contains '"name":"rowa-lsp"' "serverInfo.name"
assert_contains '"hoverProvider":true' "hoverProvider"
assert_contains '"definitionProvider":true' "definitionProvider"
assert_contains '"documentSymbolProvider":true' "documentSymbolProvider"
assert_contains '"completionProvider":{"triggerCharacters":["."]}' "completionProvider"
send_lsp '{"jsonrpc":"2.0","method":"initialized","params":{}}'

# 2. didOpen with unsaved in-memory type error (never written to disk!)
VIRTUAL_PATH="${REPO_ROOT}/tests/__virtual_unsaved_lsp_doc.rowa"
VIRTUAL_URI="file://${VIRTUAL_PATH}"
BROKEN_SRC='import { Result } from \"std/result\"\nfn greet(u) -> String { u.name }\npub fn demo() -> String {\n  greet({ age: 20 })\n}'

send_lsp "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":\"${VIRTUAL_URI}\",\"languageId\":\"rowa\",\"version\":1,\"text\":\"${BROKEN_SRC}\"}}}"
wait_for_match '"method":[[:space:]]*"textDocument/publishDiagnostics"' "didOpen diagnostics"
assert_contains "\"uri\":\"${VIRTUAL_URI}\"" "didOpen uri"
assert_contains '"line":3,"character":2' "didOpen range"
assert_contains "missing record field 'name'" "didOpen diagnostic message"

# 3. didChange fixing the buffer in memory with effects, tuples & std/result
VALID_SRC='import { Opt } from \"std/option\"\nimport { Result, tryResult } from \"std/result\"\neffect Emit {\n  fn emit(v: Int) -> Unit\n}\nfn helperPair(n: Int) -> (Int, String) {\n  Emit.emit(n)\n  (n * 2, \"ok\")\n}\npub fn compute(x: Int) -> Result<Int, String> {\n  let total = x + 10\n  tryResult(fn() => {\n    let p = handle { helperPair(total) } with { Emit.emit(_) => resume(()) }\n    p.0\n  })\n}'

send_lsp "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":\"${VIRTUAL_URI}\",\"version\":2},\"contentChanges\":[{\"text\":\"${VALID_SRC}\"}]}}"
wait_for_match '"method":[[:space:]]*"textDocument/publishDiagnostics"' "didChange clean diagnostics"
assert_contains '"diagnostics":[]' "clean diagnostics"

# 4. textDocument/hover on `helperPair`, `total`, and imported `tryResult`
send_lsp "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/hover\",\"params\":{\"textDocument\":{\"uri\":\"${VIRTUAL_URI}\"},\"position\":{\"line\":5,\"character\":5}}}"
wait_for_match '"id":[[:space:]]*2' "hover helperPair"
assert_contains 'fn helperPair(n: Int) -> (Int, String) / { Emit' "hover helperPair signature"

send_lsp "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/hover\",\"params\":{\"textDocument\":{\"uri\":\"${VIRTUAL_URI}\"},\"position\":{\"line\":12,\"character\":34}}}"
wait_for_match '"id":[[:space:]]*3' "hover local total"
assert_contains 'total: Int' "hover local total type"

send_lsp "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"textDocument/hover\",\"params\":{\"textDocument\":{\"uri\":\"${VIRTUAL_URI}\"},\"position\":{\"line\":11,\"character\":4}}}"
wait_for_match '"id":[[:space:]]*4' "hover tryResult"
assert_contains 'pub fn tryResult' "hover tryResult decl"
assert_contains 'Result<Int, String>' "hover tryResult instantiation"

# 5. textDocument/definition: same-file fn, cross-module `tryResult` in `std/result.rowa`, and `import ... "std/option"`
send_lsp "{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"textDocument/definition\",\"params\":{\"textDocument\":{\"uri\":\"${VIRTUAL_URI}\"},\"position\":{\"line\":12,\"character\":23}}}"
wait_for_match '"id":[[:space:]]*5' "definition helperPair"
assert_contains "\"uri\":\"${VIRTUAL_URI}\"" "definition helperPair uri"
assert_contains '"line":5,"character":3' "definition helperPair pos"

send_lsp "{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"textDocument/definition\",\"params\":{\"textDocument\":{\"uri\":\"${VIRTUAL_URI}\"},\"position\":{\"line\":11,\"character\":4}}}"
wait_for_match '"id":[[:space:]]*6' "definition tryResult"
assert_contains "\"uri\":\"file://${REPO_ROOT}/std/result.rowa\"" "definition tryResult uri"

send_lsp "{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"textDocument/definition\",\"params\":{\"textDocument\":{\"uri\":\"${VIRTUAL_URI}\"},\"position\":{\"line\":0,\"character\":24}}}"
wait_for_match '"id":[[:space:]]*7' "definition import std/option"
assert_contains "\"uri\":\"file://${REPO_ROOT}/std/option.rowa\"" "definition import std/option uri"

# 6. textDocument/documentSymbol
send_lsp "{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"textDocument/documentSymbol\",\"params\":{\"textDocument\":{\"uri\":\"${VIRTUAL_URI}\"}}}"
wait_for_match '"id":[[:space:]]*8' "documentSymbol"
assert_contains '"name":"Emit"' "documentSymbol Emit"
assert_contains '"name":"emit"' "documentSymbol emit"
assert_contains '"name":"helperPair"' "documentSymbol helperPair"
assert_contains '"name":"compute"' "documentSymbol compute"

# 7. textDocument/completion: Effect.op, Array dot-methods + traits, Record fields, and cross-module symbols!
COMP_SRC1='import { Opt } from \"std/option\"\nimport { Result, tryResult } from \"std/result\"\neffect Emit {\n  fn emit(v: Int) -> Unit\n}\npub fn compDemo(u: { name: String, score: Int }, xs: Array<Int>) -> String {\n  Emit.\n  \"ok\"\n}'
send_lsp "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":\"${VIRTUAL_URI}\",\"version\":3},\"contentChanges\":[{\"text\":\"${COMP_SRC1}\"}]}}"
wait_for_match '"method":[[:space:]]*"textDocument/publishDiagnostics"' "didChange completion buffer"

# 7a. Effect dot-completion on `Emit.` (line 6, char 7)
send_lsp "{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"textDocument/completion\",\"params\":{\"textDocument\":{\"uri\":\"${VIRTUAL_URI}\"},\"position\":{\"line\":6,\"character\":7}}}"
wait_for_match '"id":[[:space:]]*9' "completion Emit."
assert_contains '"label":"emit"' "completion Emit.emit"

# 7b. Inherent/trait dot-completion on `xs.` (`Array<Int>`, with `Debug` imported!)
COMP_SRC2='import { Debug } from \"std/traits\"\nimport { Opt } from \"std/option\"\nimport { Result, tryResult } from \"std/result\"\neffect Emit {\n  fn emit(v: Int) -> Unit\n}\npub fn compDemo(u: { name: String, score: Int }, xs: Array<Int>) -> String {\n  Emit.emit(1)\n  let _ = xs.\n  \"ok\"\n}'
send_lsp "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":\"${VIRTUAL_URI}\",\"version\":4},\"contentChanges\":[{\"text\":\"${COMP_SRC2}\"}]}}"
wait_for_match '"method":[[:space:]]*"textDocument/publishDiagnostics"' "didChange xs. completion buffer"

send_lsp "{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"textDocument/completion\",\"params\":{\"textDocument\":{\"uri\":\"${VIRTUAL_URI}\"},\"position\":{\"line\":8,\"character\":13}}}"
wait_for_match '"id":[[:space:]]*10' "completion xs."
assert_contains '"label":"map"' "completion xs.map"
assert_contains '"label":"filter"' "completion xs.filter"
assert_contains '"label":"debug"' "completion xs.debug (Debug trait)"

# 7c. Record field dot-completion on `u.` at tail of `-> String` fn — exercises best-effort partial spans!
COMP_SRC3='import { tryResult } from \"std/result\"\npub fn recDemo(u: { name: String, score: Int }) -> String {\n  u.\n}'
send_lsp "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":\"${VIRTUAL_URI}\",\"version\":5},\"contentChanges\":[{\"text\":\"${COMP_SRC3}\"}]}}"
wait_for_match '"method":[[:space:]]*"textDocument/publishDiagnostics"' "didChange u. completion buffer"

send_lsp "{\"jsonrpc\":\"2.0\",\"id\":11,\"method\":\"textDocument/completion\",\"params\":{\"textDocument\":{\"uri\":\"${VIRTUAL_URI}\"},\"position\":{\"line\":2,\"character\":4}}}"
wait_for_match '"id":[[:space:]]*11' "completion u."
assert_contains '"label":"name"' "completion u.name"
assert_contains '"label":"score"' "completion u.score"

# 7d. Bare identifier completion on `tryR` -> `tryResult`
COMP_SRC4='import { tryResult } from \"std/result\"\npub fn bareDemo() -> Int {\n  tryR\n}'
send_lsp "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":\"${VIRTUAL_URI}\",\"version\":6},\"contentChanges\":[{\"text\":\"${COMP_SRC4}\"}]}}"
wait_for_match '"method":[[:space:]]*"textDocument/publishDiagnostics"' "didChange tryR completion buffer"

send_lsp "{\"jsonrpc\":\"2.0\",\"id\":12,\"method\":\"textDocument/completion\",\"params\":{\"textDocument\":{\"uri\":\"${VIRTUAL_URI}\"},\"position\":{\"line\":2,\"character\":6}}}"
wait_for_match '"id":[[:space:]]*12' "completion tryR"
assert_contains '"label":"tryResult"' "completion tryResult"

# 8. shutdown + exit
send_lsp '{"jsonrpc":"2.0","id":13,"method":"shutdown","params":null}'
wait_for_match '"id":[[:space:]]*13' "shutdown"
assert_contains '"result":null' "shutdown result"

send_lsp '{"jsonrpc":"2.0","method":"exit","params":null}'
wait "$LSP_PROC_PID"

echo "✓ Pure WASI 0.3 Rowa LSP server passed initialize, diagnostics, overlay sync, hover, cross-module definition, documentSymbol & type-driven completion E2E!"
