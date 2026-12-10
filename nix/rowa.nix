# nix/rowa.nix — Developer workflow CLI (`rowa`): compiles via `rowac` and runs/tests/serves on Wasmtime
{
  pkgs,
  rowaLib,
}:
{
  rowac,
}:
pkgs.writeShellApplication {
  name = "rowa";
  runtimeInputs = [
    rowac
    pkgs.wasmtime
    pkgs.coreutils
  ];
  text = ''
    ROWAC_PREFIX=()
    if [[ "''${1:-}" == "--wasm" ]]; then
      ROWAC_PREFIX=(--wasm "''${2:?missing wasm path}")
      shift 2
    fi

    PATH_FLAGS=()
    while [[ "''${1:-}" == "--std" || "''${1:-}" == "--path" ]]; do
      FLAG="$1"
      VAL="''${2:?missing directory after $FLAG}"
      PATH_FLAGS+=("$FLAG" "$VAL")
      shift 2
    done

    WT_BASE=(-C cache=n -C parallel-compilation=y -S p3=y -W "${rowaLib.wasmOpt}" -S "cwd=$PWD" --dir=. --dir=/)

    print_usage() {
      cat >&2 <<'EOF'
rowa — Rowa Developer Workflow CLI (WASI 0.3 Runner & Compiler Driver)

Usage:
  rowa run     <file.rowa> [fnName | args...]
  rowa test    [files_or_dirs...] [--filter <substr>]
  rowa serve   <entry.rowa | component.wasm> [--addr <host:port>] [-- <wasmtime-serve-args...>]
  rowa check   <file.rowa>
  rowa build   <file.rowa> [-o <out.wasm>]
  rowa compose <upstream.wasm> <downstream.wasm> [...more.wasm] [-o <out.wasm>] [--wit <file.wit>]
  rowa fmt     [--check] [files_or_dirs...]
  rowa lsp     [--stdio]

Global options (before subcommand):
  --path <dir>  Add bare package search directory (or set ROWA_PATH)
  --std <dir>   Override standard library directory (or set ROWA_STD_DIR)
EOF
    }

    CMD="''${1:-}"
    case "$CMD" in
      ""|-h|--help|help)
        print_usage
        [[ -z "$CMD" ]] && exit 1 || exit 0
        ;;
      run)
        shift
        IN_PATH="''${1:?missing .rowa file}"
        shift
        TMP_WASM="$(mktemp "''${TMPDIR:-/tmp}/rowa-run-XXXXXX.wasm")"
        trap 'rm -f "$TMP_WASM"' EXIT
        if [[ $# -eq 1 && "''${1:0:1}" != "-" ]]; then
          rowac "''${ROWAC_PREFIX[@]}" "''${PATH_FLAGS[@]}" compile-run "$IN_PATH" -o "$TMP_WASM" --fn "$1"
        else
          rowac "''${ROWAC_PREFIX[@]}" "''${PATH_FLAGS[@]}" compile-run "$IN_PATH" -o "$TMP_WASM"
        fi
        wasmtime run -S http=y -S inherit-network=y -S allow-ip-name-lookup=y -S inherit-env=y "''${WT_BASE[@]}" "$TMP_WASM" "$@"
        ;;
      test)
        shift
        TMP_WASM="$(mktemp "''${TMPDIR:-/tmp}/rowa-test-XXXXXX.wasm")"
        trap 'rm -f "$TMP_WASM"' EXIT
        rowac "''${ROWAC_PREFIX[@]}" "''${PATH_FLAGS[@]}" compile-test -o "$TMP_WASM" "$@"
        wasmtime run -S inherit-env=y "''${WT_BASE[@]}" "$TMP_WASM"
        ;;
      serve)
        shift
        TARGET="''${1:?missing .rowa or .wasm file}"
        shift
        ADDR="127.0.0.1:8080"
        EXTRA_SERVE=()
        while [[ $# -gt 0 ]]; do
          case "$1" in
            --addr)
              ADDR="''${2:?missing address after --addr}"
              shift 2
              ;;
            --)
              shift
              EXTRA_SERVE+=("$@")
              break
              ;;
            *)
              EXTRA_SERVE+=("$1")
              shift
              ;;
          esac
        done
        if [[ "$TARGET" == *.wasm ]]; then
          exec wasmtime serve -S cli=y -S http=y -S inherit-network=y -S allow-ip-name-lookup=y -S inherit-env=y "''${WT_BASE[@]}" --addr "$ADDR" "''${EXTRA_SERVE[@]}" "$TARGET"
        else
          TMP_WASM="$(mktemp "''${TMPDIR:-/tmp}/rowa-serve-XXXXXX.wasm")"
          trap 'rm -f "$TMP_WASM"' EXIT
          rowac "''${ROWAC_PREFIX[@]}" "''${PATH_FLAGS[@]}" build "$TARGET" -o "$TMP_WASM" >/dev/null
          wasmtime serve -S cli=y -S http=y -S inherit-network=y -S allow-ip-name-lookup=y -S inherit-env=y "''${WT_BASE[@]}" --addr "$ADDR" "''${EXTRA_SERVE[@]}" "$TMP_WASM"
        fi
        ;;
      check|build|compose|dump-core|fmt|lsp)
        exec rowac "''${ROWAC_PREFIX[@]}" "''${PATH_FLAGS[@]}" "$@"
        ;;
      *)
        echo "✗ unknown command '$CMD'" >&2
        print_usage
        exit 1
        ;;
    esac
  '';
}
