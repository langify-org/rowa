# nix/rowa.nix — Minimal WASI `exec` host runtime discharging the `HostExec` algebraic effect
{
  pkgs,
  rowaLib,
}:
{
  cliCwasm,
  defaultStd,
}:
pkgs.writeShellApplication {
  name = "rowa";
  runtimeInputs = [
    pkgs.wasmtime
    pkgs.coreutils
  ];
  text = ''
    tmp="$(mktemp -d)"
    trap 'rm -rf "$tmp"' EXIT

    wasmtime run --allow-precompiled ${rowaLib.wasmFlags} \
      -S p3=y -S inherit-env=y -S "cwd=$PWD" --dir=. --dir=/ --dir="$tmp" \
      --env "ROWA_STD_DIR=''${ROWA_STD_DIR:-${defaultStd}}" \
      --env "ROWA_EXEC_DIR=$tmp" \
      "${cliCwasm}" "$@"

    if [[ -f "$tmp/argv" ]]; then
      mapfile -d ''' -t cmd < "$tmp/argv"
      "''${cmd[@]}"
    fi
  '';
}
