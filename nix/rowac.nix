# nix/rowac.nix — Thin Wasmtime host supervisor for `rowac.wasm`
# All directory traversal, formatting, and multi-file test suite aggregation live in Pure Rowa (`src/cli.rowa`).
{
  pkgs,
  lib,
  rowaLib,
}:
{
  defaultWasm,
  defaultStd,
  allowWorktreeOverride ? false,
}:
let
  defaultCwasm = rowaLib.compileCwasm "rowac-default" defaultWasm;
in
pkgs.writeShellApplication {
  name = "rowac";
  runtimeInputs = [
    pkgs.wasmtime
    pkgs.coreutils
  ];
  text = ''
    ACTIVE_WASM="''${ROWAC_WASM:-}"
    ACTIVE_STD="''${ROWA_STD_DIR:-}"
    ${lib.optionalString allowWorktreeOverride ''
      if [[ -z "$ACTIVE_WASM" && -f "$PWD/bootstrap/rowac.wasm" && -f "$PWD/std/mod.rowa" ]]; then
        ACTIVE_WASM="$PWD/bootstrap/rowac.wasm"
        ACTIVE_STD="''${ACTIVE_STD:-$PWD/std}"
      fi
    ''}
    ACTIVE_STD="''${ACTIVE_STD:-${defaultStd}}"

    if [[ "''${1:-}" == "--wasm" ]]; then
      ACTIVE_WASM="''${2:?missing wasm path}"
      shift 2
    fi

    WT_FLAGS=(-C cache=n -S p3=y -W "${rowaLib.wasmOpt}" -S "cwd=$PWD" --dir=. --dir=/ --env "ROWA_STD_DIR=$ACTIVE_STD")
    run_compiler() {
      if [[ -z "$ACTIVE_WASM" || "$ACTIVE_WASM" -ef "${defaultWasm}" ]]; then
        wasmtime run --allow-precompiled "''${WT_FLAGS[@]}" "${defaultCwasm}" "$@"
      else
        wasmtime run -C parallel-compilation=y "''${WT_FLAGS[@]}" "$ACTIVE_WASM" "$@"
      fi
    }

    CMD="''${1:-}"
    case "$CMD" in
      run)
        shift
        IN_PATH="''${1:?missing .rowa file}"
        shift
        TMP_WASM="$(mktemp "''${TMPDIR:-/tmp}/rowac-run-XXXXXX.wasm")"
        trap 'rm -f "$TMP_WASM"' EXIT
        if [[ $# -eq 1 && "''${1:0:1}" != "-" ]]; then
          run_compiler compile-run "$IN_PATH" -o "$TMP_WASM" --fn "$1"
        else
          run_compiler compile-run "$IN_PATH" -o "$TMP_WASM"
        fi
        wasmtime run -C parallel-compilation=y -S http=y -S inherit-env=y "''${WT_FLAGS[@]}" "$TMP_WASM" "$@"
        ;;
      test)
        shift
        TMP_WASM="$(mktemp "''${TMPDIR:-/tmp}/rowac-test-XXXXXX.wasm")"
        trap 'rm -f "$TMP_WASM"' EXIT
        run_compiler compile-test -o "$TMP_WASM" "$@"
        wasmtime run -C parallel-compilation=y -S inherit-env=y "''${WT_FLAGS[@]}" "$TMP_WASM"
        ;;
      *)
        run_compiler "$@"
        ;;
    esac
  '';
}
