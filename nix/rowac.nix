# nix/rowac.nix — Pure Wasmtime launcher for `rowac.cwasm` (zero `HostExec` capability)
{
  pkgs,
  rowaLib,
}:
{
  compilerCwasm,
  defaultStd,
}:
pkgs.writeShellApplication {
  name = "rowac";
  runtimeInputs = [ pkgs.wasmtime ];
  text = ''
    exec wasmtime run --allow-precompiled ${rowaLib.wasmFlags} \
      -S p3=y -S inherit-env=y -S "cwd=$PWD" --dir=. --dir=/ \
      --env "ROWA_STD_DIR=''${ROWA_STD_DIR:-${defaultStd}}" \
      --env "ROWA_EXEC_DIR=" \
      "${compilerCwasm}" "$@"
  '';
}
