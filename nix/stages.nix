# nix/stages.nix — Declarative 3-stage bootstrap DAG (`seed -> stage1 -> stage2 -> stage3`)
{
  pkgs,
  sources,
  rowaLib,
  rowacSeed,
}:
let
  stdDir = "${sources.compilerSrc}/std";

  seedTc = rowaLib.mkToolchain {
    compilerWasm = ../bootstrap/rowac.wasm;
    inherit stdDir;
  };
  stage1 = seedTc.build {
    name = "rowac-stage1";
    src = sources.compilerSrc;
    entry = "src/cli.rowa";
  };

  stage1Tc = rowaLib.mkToolchain {
    compilerWasm = stage1;
    inherit stdDir;
  };
  stage2 = stage1Tc.build {
    name = "rowac-stage2";
    src = sources.compilerSrc;
    entry = "src/cli.rowa";
  };

  stage2Tc = rowaLib.mkToolchain {
    compilerWasm = stage2;
    inherit stdDir;
  };
  stage3 = stage2Tc.build {
    name = "rowac-stage3";
    src = sources.compilerSrc;
    entry = "src/cli.rowa";
  };

  # Copies, not symlinks: a WASI preopen refuses a link that leaves its directory.
  stages = pkgs.runCommand "rowac-stages" { } ''
    mkdir "$out"
    cp ${stage1} "$out/stage1.wasm"
    cp ${stage2} "$out/stage2.wasm"
    cp ${stage3} "$out/stage3.wasm"
  '';

  # `mkPromote` gates `stages` on `requiredChecks` in the Nix DAG itself so `stage2`
  # cannot be promoted unless every parallel verification derivation has succeeded.
  mkPromote =
    requiredChecks:
    let
      verifiedStages = pkgs.runCommand "rowac-verified-stages" { deps = requiredChecks; } ''
        cp -r ${stages} "$out"
      '';
    in
    pkgs.writeShellApplication {
      name = "rowa-promote";
      text = ''
        exec ${rowacSeed}/bin/rowac run bootstrap/seed.rowa promote "$PWD/bootstrap" "${verifiedStages}"
      '';
    };

  syncWit = pkgs.writeShellApplication {
    name = "rowa-sync-wit";
    text = ''
      cp -f "${pkgs.wasmtime.src}/crates/wasi/src/p3/wit/deps/"*.wit std/wasi/wit/
      cp -f "${pkgs.wasmtime.src}/crates/wasi-http/src/p3/wit/deps/http.wit" std/wasi/wit/
      chmod 644 std/wasi/wit/*.wit
    '';
  };
in
{
  inherit
    stage1
    stage2
    stage3
    stage2Tc
    stages
    mkPromote
    syncWit
    ;
}
