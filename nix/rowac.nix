# nix/rowac.nix — Pure Wasmtime host wrapper for `rowac.wasm` (Compiler, Linker, Formatter & LSP)
# Executes zero user Wasm binaries and holds zero host HTTP/socket authority; execution lives in `nix/rowa.nix`.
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
    ACTIVE_PATH="''${ROWA_PATH:-}"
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

    CMD="''${1:-}"
    case "$CMD" in
      run|test|serve)
        echo "✗ 'rowac' is the pure compiler; use 'rowa $CMD ...' to execute components on Wasmtime" >&2
        exit 1
        ;;
    esac

    WT_FLAGS=(-C cache=n -S p3=y -W "${rowaLib.wasmOpt}" -S "cwd=$PWD" --dir=. --dir=/ --env "ROWA_STD_DIR=$ACTIVE_STD")
    if [[ -n "$ACTIVE_PATH" ]]; then
      WT_FLAGS+=(--env "ROWA_PATH=$ACTIVE_PATH")
    fi

    if [[ -z "$ACTIVE_WASM" || "$ACTIVE_WASM" -ef "${defaultWasm}" ]]; then
      exec wasmtime run --allow-precompiled "''${WT_FLAGS[@]}" "${defaultCwasm}" "$@"
    else
      exec wasmtime run -C parallel-compilation=y "''${WT_FLAGS[@]}" "$ACTIVE_WASM" "$@"
    fi
  '';
}
