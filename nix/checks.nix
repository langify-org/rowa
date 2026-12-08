# nix/checks.nix — Pure declarative Nix verification DAG (`nix flake check`)
{
  pkgs,
  lib,
  sources,
  rowaLib,
  seedTc,
  stage2Tc,
  stages,
}:
let
  wasmtimeBin = lib.getExe pkgs.wasmtime;

  # Pure Nix evaluation-time check: `std/wasi/wit/*.wit` matches Nix-pinned Wasmtime P3 WITs byte-for-byte.
  wasiCoreWits = [
    "cli.wit"
    "clocks.wit"
    "filesystem.wit"
    "random.wit"
    "sockets.wit"
  ];
  witParityHolds =
    lib.all (
      f:
      builtins.readFile "${pkgs.wasmtime.src}/crates/wasi/src/p3/wit/deps/${f}"
      == builtins.readFile "${sources.stdWitSrc}/${f}"
    ) wasiCoreWits
    && (
      builtins.readFile "${pkgs.wasmtime.src}/crates/wasi-http/src/p3/wit/deps/http.wit"
      == builtins.readFile "${sources.stdWitSrc}/http.wit"
    );

  # Pure Nix evaluation-time check: zero `sorry` / `axiom` / `admit` tokens in `proof/Soundness.lean`.
  proofText = " " + builtins.readFile "${sources.proofSrc}/Soundness.lean" + " ";
  proofHasNoSorry =
    builtins.length (builtins.split "[^A-Za-z0-9_](sorry|axiom|admit)[^A-Za-z0-9_]" proofText) == 1;

  # Declarative build derivations for unit, compiler, WASI 0.3, HTTP, compose & LSP targets
  seedJudgeWasm = seedTc.build {
    name = "seed-judge";
    src = sources.judgeSrc;
    entry = "bootstrap/seed.rowa";
  };

  unitSuiteWasm = stage2Tc.buildTestSuite {
    name = "unit-suite";
    src = sources.unitSrc;
    targets = [ "tests/unit" ];
  };

  failingSpecSrc = pkgs.writeTextDir "failing_spec.rowa" ''
    pub fn testPass() -> Bool { 2 + 2 == 4 }
    pub fn testBroken() -> Bool { 1 == 2 }
  '';
  failingSuiteWasm = stage2Tc.buildTestSuite {
    name = "failing-suite";
    src = failingSpecSrc;
    targets = [ "failing_spec.rowa" ];
  };
  failingSuiteCheck = stage2Tc.runComponent {
    name = "rowa-check-failing-test";
    wasm = failingSuiteWasm;
    expectFailure = true;
  };

  fmtUnitWasm = stage2Tc.buildTestSuite {
    name = "fmt-unit";
    src = sources.compilerTestSrc;
    targets = [ "tests/compiler/fmt.rowa" ];
  };
  fmtUnitCheck = stage2Tc.runComponent {
    name = "rowa-check-fmt-unit";
    wasm = fmtUnitWasm;
  };
  soundnessWasm = stage2Tc.build {
    name = "compiler-soundness";
    src = sources.compilerTestSrc;
    entry = "tests/compiler/soundness.rowa";
  };

  webappWasm = stage2Tc.build {
    name = "webapp";
    src = sources.wasiSrc;
    entry = "examples/webapp/app.rowa";
  };
  coreExportsCheck = stage2Tc.verifyCoreExports {
    name = "rowa-check-core-wasm";
    cases = [
      {
        wasm = stage2Tc.build {
          name = "wt-showcase";
          src = sources.wasiSrc;
          entry = "examples/showcase.rowa";
        };
        export = "demoClosuresAndRec";
        expected = "140";
      }
      {
        wasm = stage2Tc.build {
          name = "wt-edge";
          src = sources.wasiSrc;
          entry = "tests/unit/edge_cases.rowa";
        };
        export = "testHigherOrderEffect";
        expected = "45";
      }
      {
        wasm = stage2Tc.build {
          name = "wt-num";
          src = sources.wasiSrc;
          entry = "tests/unit/primitives_num.rowa";
        };
        export = "testDirectInt64";
        expected = "7000000000042";
      }
      {
        wasm = stage2Tc.build {
          name = "wt-float";
          src = sources.wasiSrc;
          entry = "tests/unit/primitives_num.rowa";
        };
        export = "testDirectFloat";
        expected = "6.25";
      }
      {
        wasm = stage2Tc.build {
          name = "wt-json";
          src = sources.wasiSrc;
          entry = "tests/unit/json.rowa";
        };
        export = "testWasmtimeNativeChecksum";
        expected = "164";
      }
      {
        wasm = stage2Tc.build {
          name = "wt-deep";
          src = sources.wasiSrc;
          entry = "tests/unit/deep_effects.rowa";
        };
        export = "testWasmtimeDeepEffects";
        expected = "42";
      }
      {
        wasm = stage2Tc.build {
          name = "wt-concur";
          src = sources.wasiSrc;
          entry = "tests/unit/async_concur.rowa";
        };
        export = "testAsyncConcurBool";
        expected = "1";
      }
    ];
  };
  wasiCliWasm = stage2Tc.build {
    name = "wasi-p3-cli";
    src = sources.wasiSrc;
    entry = "tests/e2e/wasi_p3_cli.rowa";
  };
  wasiCliCheck = stage2Tc.runComponent {
    name = "rowa-check-wasi-cli";
    wasm = wasiCliWasm;
    src = sources.wasiSrc;
    writableWorkdir = true;
    args = [
      "alpha"
      "p3_fs.txt"
    ];
    env.ROWA_P3_TAG = "pure-wit";
  };
  wasiConcurWasm = stage2Tc.build {
    name = "wasi-p3-concur";
    src = sources.wasiSrc;
    entry = "tests/e2e/wasi_p3_concur.rowa";
  };

  httpServerWasm = stage2Tc.build {
    name = "http-server";
    src = sources.httpSrc;
    entry = "examples/http_service/server.rowa";
  };
  httpMiddlewareWasm = stage2Tc.build {
    name = "http-middleware";
    src = sources.httpSrc;
    entry = "examples/http_service/middleware.rowa";
  };
  httpComposedWasm = stage2Tc.compose {
    name = "http-composed";
    components = [
      httpMiddlewareWasm
      httpServerWasm
    ];
  };
  httpClientCwasm = rowaLib.compileCwasm "http-client" (
    stage2Tc.build {
      name = "http-client";
      src = sources.httpSrc;
      entry = "tests/e2e/wasi_p3_http.rowa";
    }
  );

  lspStdioWasm = stage2Tc.build {
    name = "lsp-stdio";
    src = sources.lspSrc;
    entry = "tests/e2e/lsp_stdio.rowa";
  };
  lspRequests = stage2Tc.runComponent {
    name = "rowa-lsp-requests.rpc";
    wasm = lspStdioWasm;
    args = [
      "emit-requests"
      "${sources.lspSrc}"
    ];
    captureStdout = true;
  };
  lspResponses = pkgs.runCommand "rowa-lsp-responses.rpc" { } ''
    ${wasmtimeBin} run --allow-precompiled -S p3=y ${rowaLib.wasmFlags} --dir=/ --env ROWA_STD_DIR=${sources.lspSrc}/std ${stage2Tc.compilerCwasm} lsp < ${lspRequests} > "$out"
  '';
in
{
  seed = seedTc.runComponent {
    name = "rowa-check-seed";
    wasm = seedJudgeWasm;
    args = [
      "check"
      "${sources.judgeSrc}/bootstrap"
      "${stages}"
    ];
  };

  proof =
    if !proofHasNoSorry then
      throw "proof/Soundness.lean contains a forbidden sorry, axiom, or admit"
    else
      pkgs.runCommand "rowa-check-proof" { nativeBuildInputs = [ pkgs.lean4 ]; } ''
        export HOME="$TMPDIR"
        cp -r ${sources.proofSrc} work && chmod -R u+w work && cd work
        lake build Soundness
        touch "$out"
      '';

  wit =
    if !witParityHolds then
      throw "std/wasi/wit/*.wit drifted from Nix-pinned wasmtime (run 'nix run .#sync-wit')"
    else
      pkgs.emptyFile;

  fmt = stage2Tc.checkFmt {
    src = sources.fmtSrc;
    targets = [
      "src"
      "std"
      "bootstrap"
      "examples"
      "tests"
    ];
  };

  unit = stage2Tc.runComponent {
    name = "rowa-check-unit";
    wasm = unitSuiteWasm;
    src = sources.unitSrc;
    extraDeps = [ failingSuiteCheck ];
  };

  compiler = stage2Tc.runComponent {
    name = "rowa-check-compiler";
    wasm = soundnessWasm;
    src = sources.compilerTestSrc;
    extraDeps = [ fmtUnitCheck ];
  };

  wasi = stage2Tc.runComponent {
    name = "rowa-check-wasi";
    wasm = wasiConcurWasm;
    extraDeps = [
      webappWasm
      coreExportsCheck
      wasiCliCheck
    ];
  };

  http = pkgs.runCommand "rowa-check-http" { } ''
    ${wasmtimeBin} serve -S p3=y ${rowaLib.wasmFlags} --addr 127.0.0.1:18080 ${httpServerWasm} >/dev/null 2>&1 &
    ${wasmtimeBin} serve -S p3=y ${rowaLib.wasmFlags} --addr 127.0.0.1:18081 ${httpComposedWasm} >/dev/null 2>&1 &
    ${wasmtimeBin} run --allow-precompiled -S p3=y -S http=y ${rowaLib.wasmFlags} ${httpClientCwasm} direct 127.0.0.1:18080
    ${wasmtimeBin} run --allow-precompiled -S p3=y -S http=y ${rowaLib.wasmFlags} ${httpClientCwasm} composed 127.0.0.1:18081
    touch "$out"
  '';

  lsp = stage2Tc.runComponent {
    name = "rowa-check-lsp";
    wasm = lspStdioWasm;
    args = [
      "verify-responses"
      "${sources.lspSrc}"
      "${lspResponses}"
    ];
  };
}
