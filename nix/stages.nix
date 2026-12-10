# nix/stages.nix — Declarative 3-stage bootstrap DAG (`seed -> stage1 -> stage2 -> stage3`)
{
  pkgs,
  sources,
  rowaLib,
}:
let
  stdDir = "${sources.compilerSrc}/packages/std";

  seedTc = rowaLib.mkToolchain {
    compilerWasm = ../bootstrap/rowac.wasm;
    inherit stdDir;
  };
  seedJudgeWasm = seedTc.build {
    name = "seed-judge";
    src = sources.judgeSrc;
    entry = "bootstrap/seed.rowa";
  };
  seedJudgeCwasm = rowaLib.compileCwasm "seed-judge" seedJudgeWasm;

  stage1 = seedTc.build {
    name = "rowac-stage1";
    src = sources.compilerSrc;
    entry = "packages/rowac/main.rowa";
  };

  stage1Tc = rowaLib.mkToolchain {
    compilerWasm = stage1;
    inherit stdDir;
  };
  stage2 = stage1Tc.build {
    name = "rowac-stage2";
    src = sources.compilerSrc;
    entry = "packages/rowac/main.rowa";
  };

  stage2Tc = rowaLib.mkToolchain {
    compilerWasm = stage2;
    inherit stdDir;
  };
  stage3 = stage2Tc.build {
    name = "rowac-stage3";
    src = sources.compilerSrc;
    entry = "packages/rowac/main.rowa";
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
      runtimeInputs = [ pkgs.wasmtime ];
      text = ''
        exec wasmtime run --allow-precompiled -S p3=y ${rowaLib.wasmFlags} -S "cwd=$PWD" --dir=. --dir=/ "${seedJudgeCwasm}" promote "$PWD/bootstrap" "${verifiedStages}"
      '';
    };

  syncWit = pkgs.writeShellApplication {
    name = "rowa-sync-wit";
    text = ''
      cp -f "${pkgs.wasmtime.src}/crates/wasi/src/p3/wit/deps/"*.wit packages/std/wasi/wit/
      cp -f "${pkgs.wasmtime.src}/crates/wasi-http/src/p3/wit/deps/http.wit" packages/std/wasi/wit/
      chmod 644 packages/std/wasi/wit/*.wit
    '';
  };
in
{
  inherit
    seedJudgeWasm
    stage1
    stage2
    stage3
    stage2Tc
    stages
    mkPromote
    syncWit
    ;
}
