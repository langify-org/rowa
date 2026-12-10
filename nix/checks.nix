# nix/checks.nix — Orthogonal declarative verification DAG (`nix flake check`)
#
# Suite taxonomy (each top-level check owns a single non-overlapping axis):
# - `seed`:        Self-hosting bootstrap fingerprint, currency (`seed == stage1`), and fixed point (`stage2 == stage3`)
# - `arch`:        Pure Rowa philosophy & repository invariants (import DAGs, 95 single-use intrinsics, bilingual doc trees, `Boundary.lean` lock, `README` example)
# - `wit`:         Byte-for-byte parity with Nix-pinned Wasmtime WASI 0.3 `.wit` definitions
# - `fmt`:         Idempotent formatting across all `.rowa` sources
# - `proof`:       Lean 4 mechanized soundness metatheory (`0 sorry`), `Boundary.lean` type lock, and `rowa-certify`
# - `certify`:     100% repository-wide Lean 4 kernel translation validation (`rowa-certify check --max-gap 0`)
# - `conformance`: Differential conformance (`Eval.lean` vs Wasmtime Core Wasm 3.0) and pure Core Wasm 3.0 execution
# - `unit`:        Language, `std`, and virtualized WASI 0.3 mock unit suite (`rowa test tests/unit`)
# - `compiler`:    Modular compiler, typing, effect, linearity, module, runner-capability & formatter suite (`rowa test`)
# - `wasi`:        Live WASI 0.3 host CLI, filesystem, clocks, RNG, concurrent fibers, sockets & component composition E2E
# - `http`:        Live WASI 0.3 HTTP server, composed policy middleware, and Rowa HTTP client loopback E2E
# - `lsp`:         Live LSP 3.17 JSON-RPC 2.0 stdio session E2E
# - `downstream`:  External Flake consumer (`ROWA_PATH` + `.wit`), starter templates, and live `rowa run` E2E
{
  pkgs,
  lib,
  sources,
  rowaLib,
  seedTc,
  stage2Tc,
  stage2Rowa,
  stages,
}:
let
  wasmtimeBin = lib.getExe pkgs.wasmtime;

  workspaceDeps = {
    rowac = sources.rowacPkgSrc;
    rowa = sources.rowaPkgSrc;
  };

  # 1. `wit`: Pure Nix evaluation-time parity between `packages/std/wasi/wit/*.wit` and Nix-pinned Wasmtime P3 WITs.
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

  # 2. `proof`: Lean 4 soundness metatheory, type-locked TCB manifest (`Boundary`), and `rowa-certify` binary.
  proofPkg =
    pkgs.runCommandCC "rowa-check-proof" { nativeBuildInputs = [ pkgs.lean4 ]; } ''
      export HOME="$TMPDIR"
      cp -r ${sources.proofSrc} work && chmod -R u+w work && cd work
      lake build Soundness Boundary rowa-certify
      mkdir -p "$out/bin"
      cp .lake/build/bin/rowa-certify "$out/bin/rowa-certify"
    '';

  # 3. `seed`: Bootstrap judge compiled by the existing seed (never by the stage under judgement).
  seedJudgeWasm = seedTc.build {
    name = "seed-judge";
    src = sources.judgeSrc;
    entry = "bootstrap/seed.rowa";
  };

  # 4. `arch`: Pure Rowa repository architecture, import-DAG, intrinsic-confinement & bilingual doc checker.
  archSuiteWasm = stage2Tc.buildTestSuite {
    name = "arch-suite";
    src = sources.archSrc;
    targets = [ "tests/compiler/arch.rowa" ];
    deps = workspaceDeps;
  };

  # 5. `unit`: Standard library, language semantics & virtualized WASI 0.3 mock unit suite (+ failure exit-code guard).
  unitSuiteWasm = stage2Tc.buildTestSuite {
    name = "unit-suite";
    src = sources.unitSrc;
    targets = [ "tests/unit" ];
  };
  failingSpecSrc = pkgs.writeTextDir "failing_spec.rowa" ''
    pub fn testPass() -> Bool { 2 + 2 == 4 }
    pub fn testBroken() -> Bool { 1 == 2 }
  '';
  failingSuiteCheck = stage2Tc.runComponent {
    name = "rowa-check-failing-test";
    wasm = stage2Tc.buildTestSuite {
      name = "failing-suite";
      src = failingSpecSrc;
      targets = [ "failing_spec.rowa" ];
    };
    expectFailure = true;
  };

  # 6. `compiler`: Modular negative/positive compiler specification suite (`rowa test`).
  compilerSuiteTargets = [
    "tests/compiler/typing.rowa"
    "tests/compiler/effects.rowa"
    "tests/compiler/linearity.rowa"
    "tests/compiler/modules_and_runner.rowa"
    "tests/compiler/fmt.rowa"
  ];
  compilerSuiteWasm = stage2Tc.buildTestSuite {
    name = "compiler-suite";
    src = sources.compilerTestSrc;
    targets = compilerSuiteTargets;
    deps = workspaceDeps;
  };

  # 7. `certify` & `conformance`: Comprehensive Core IR JSON dumps and Pure Core Wasm 3.0 targets.
  extractRowaBlocks =
    mdPath:
    let
      afterOpen = lib.tail (lib.splitString "```rowa\n" (builtins.readFile mdPath));
    in
    map (seg: builtins.head (lib.splitString "\n```" seg)) afterOpen;
  readmeExampleSrc = pkgs.writeTextDir "readme_example.rowa" (
    (lib.concatStringsSep "\n\n" (extractRowaBlocks "${sources.readmeDocsSrc}/README.md")) + "\n"
  );

  buildConformanceTarget =
    name: entry:
    {
      wasm = stage2Tc.build {
        inherit name entry;
        src = sources.conformanceSrc;
      };
      coreJson = stage2Tc.dumpCore {
        inherit name entry;
        src = sources.conformanceSrc;
      };
    };

  cfShowcase = buildConformanceTarget "showcase" "examples/showcase.rowa";
  cfEdge = buildConformanceTarget "edge-cases" "tests/unit/edge_cases.rowa";
  cfNum = buildConformanceTarget "primitives-num" "tests/unit/primitives_num.rowa";
  cfJson = buildConformanceTarget "json" "tests/unit/json.rowa";
  cfDeep = buildConformanceTarget "deep-effects" "tests/unit/deep_effects.rowa";
  cfMut = buildConformanceTarget "local-mut-loops" "tests/unit/local_mut_loops.rowa";
  cfPats = buildConformanceTarget "rich-patterns" "tests/unit/rich_patterns.rowa";
  cfMockPure = buildConformanceTarget "wasi-mock-pure" "tests/unit/wasi_clocks_random.rowa";
  cfCrypto = buildConformanceTarget "crypto-encoding" "tests/unit/crypto_encoding.rowa";

  wtConcurWasm = stage2Tc.build {
    name = "wt-concur";
    src = sources.conformanceSrc;
    entry = "tests/unit/async_concur.rowa";
  };
  wtWasiMockFullWasm = stage2Tc.build {
    name = "wt-wasi-mock-full";
    src = sources.unitSrc;
    entry = "tests/unit/wasi_mock.rowa";
  };

  # Differential conformance (`Eval.lean` oracle == Wasmtime Core Wasm 3.0)
  differentialCases = [
    {
      target = cfShowcase;
      export = "demoClosuresAndRec";
      expected = "140";
    }
    {
      target = cfEdge;
      export = "testHigherOrderEffect";
      expected = "45";
    }
    {
      target = cfEdge;
      export = "testMiddlewareForwarding";
      expected = "73";
    }
    {
      target = cfNum;
      export = "testDirectInt64";
      expected = "7000000000042";
    }
    {
      target = cfNum;
      export = "testDirectFloat";
      expected = "6.25";
    }
    {
      target = cfNum;
      export = "testLosslessInt32AndOpPolyBool";
      isBool = true;
      expected = "true";
    }
    {
      target = cfJson;
      export = "testWasmtimeNativeChecksum";
      expected = "164";
    }
    {
      target = cfDeep;
      export = "testWasmtimeDeepEffects";
      expected = "42";
    }
    {
      target = cfDeep;
      export = "testScopedMutMultiShotBool";
      isBool = true;
      expected = "true";
    }
    {
      target = cfDeep;
      export = "testOpenVariantErrorUnionBool";
      isBool = true;
      expected = "true";
    }
    {
      target = cfDeep;
      export = "testModelCheckerInterleavingsBool";
      isBool = true;
      expected = "true";
    }
    {
      target = cfDeep;
      export = "testLexicalScopedMaskBool";
      isBool = true;
      expected = "true";
    }
    {
      target = cfMut;
      export = "testUserDefinedCombinatorBool";
      isBool = true;
      expected = "true";
    }
    {
      target = cfPats;
      export = "testRichPatternsBool";
      isBool = true;
      expected = "true";
    }
    {
      target = cfMockPure;
      export = "testPureVirtualKitConformanceBool";
      isBool = true;
      expected = "true";
    }
    {
      target = cfCrypto;
      export = "testCryptoConformanceSmokeBool";
      isBool = true;
      expected = "true";
    }
  ];

  # Pure Core Wasm 3.0 execution cases (structured fibers & virtualized WASI 0.3 channels without Component ABI)
  pureCoreOnlyCases = [
    {
      wasm = wtConcurWasm;
      export = "testAsyncConcurBool";
      expected = "1";
    }
    {
      wasm = wtWasiMockFullWasm;
      export = "testVirtualClockAndSeededRngKit";
      expected = "1";
    }
    {
      wasm = wtWasiMockFullWasm;
      export = "testVirtualCliAndStdioStreams";
      expected = "1";
    }
    {
      wasm = wtWasiMockFullWasm;
      export = "testMemFsAndChaosFaultInjection";
      expected = "1";
    }
    {
      wasm = wtWasiMockFullWasm;
      export = "testMockHttpChaosRetryAndVirtualBackoff";
      expected = "1";
    }
    {
      wasm = wtWasiMockFullWasm;
      export = "testUnifiedChannelsAndMethods";
      expected = "1";
    }
    {
      wasm = wtWasiMockFullWasm;
      export = "testVirtualSocketsTcpUdpDnsAndChaos";
      expected = "1";
    }
  ];

  # Every remaining repository `.rowa` entrypoint not already dumped in `cf*` above, certified with `C(gap) = 0`.
  extraCertifyEntries = [
    "packages/rowac/main.rowa"
    "packages/rowa/main.rowa"
    "bootstrap/seed.rowa"
    "examples/effect_patterns.rowa"
    "examples/http_service/server.rowa"
    "examples/http_service/middleware.rowa"
    "examples/webapp/app.rowa"
    "templates/default/src/main.rowa"
    "templates/default/tests/lib_test.rowa"
    "templates/http-service/src/server.rowa"
    "templates/http-service/tests/router_test.rowa"
    "tests/unit/async_concur.rowa"
    "tests/unit/examples_check.rowa"
    "tests/unit/http.rowa"
    "tests/unit/sha256.rowa"
    "tests/unit/std_lib.rowa"
    "tests/unit/traits_and_methods.rowa"
    "tests/unit/wasi_mock.rowa"
    "tests/unit/wit_frontend.rowa"
    "tests/compiler/arch.rowa"
    "tests/compiler/typing.rowa"
    "tests/compiler/effects.rowa"
    "tests/compiler/linearity.rowa"
    "tests/compiler/modules_and_runner.rowa"
    "tests/compiler/fmt.rowa"
    "tests/e2e/lsp_stdio.rowa"
    "tests/e2e/wasi_mock_consumer.rowa"
    "tests/e2e/wasi_mock_provider.rowa"
    "tests/e2e/wasi_p3_cli.rowa"
    "tests/e2e/wasi_p3_concur.rowa"
    "tests/e2e/wasi_p3_http.rowa"
    "tests/e2e/wasi_p3_sockets.rowa"
  ];
  readmeExampleCoreJson = stage2Tc.dumpCore {
    name = "readme-example";
    src = readmeExampleSrc;
    entry = "readme_example.rowa";
  };
  dumpExtraCmd =
    i: entry:
    "${wasmtimeBin} run --allow-precompiled -S p3=y ${rowaLib.wasmFlags} -S \"cwd=$PWD\" --dir=. --dir=/ --env ROWA_STD_DIR=${sources.stdOnlySrc} --env ROWA_PATH=${rowaLib.mkRowaPath workspaceDeps} ${stage2Tc.compilerCwasm} dump-core ${lib.escapeShellArg entry} -o \"$out/${toString i}.core.json\" >/dev/null";

  # Partition into 3 memory-bounded parallel shards so 32-core machines do not OOM
  # spawning 8 simultaneous 135 MB compiler-SDK dumps/certifications at once.
  mkExtraCertifyShard =
    shardIdx: entries:
    let
      jsons = pkgs.runCommand "rowa-repo-core-jsons-${toString shardIdx}" { } ''
        mkdir -p "$out"
        cd ${sources.certifyRepoSrc}
        ${lib.concatStringsSep "\n" (lib.imap0 dumpExtraCmd entries)}
      '';
    in
    pkgs.runCommand "rowa-check-certify-shard-${toString shardIdx}" { } ''
      ${proofPkg}/bin/rowa-certify check --max-gap ${toString certifyMaxGap} ${jsons}/*.core.json > "$out"
    '';

  extraShard0 = lib.filter (e: e != null) (
    lib.imap0 (i: e: if lib.mod i 3 == 0 then e else null) extraCertifyEntries
  );
  extraShard1 = lib.filter (e: e != null) (
    lib.imap0 (i: e: if lib.mod i 3 == 1 then e else null) extraCertifyEntries
  );
  extraShard2 = lib.filter (e: e != null) (
    lib.imap0 (i: e: if lib.mod i 3 == 2 then e else null) extraCertifyEntries
  );

  # Upper bound on tier C: locked to 0 (`Boundary.theorem_zero_gap_assumptions`).
  certifyMaxGap = 0;

  baseCertifyShard = pkgs.runCommand "rowa-check-certify-base" { } ''
    ${proofPkg}/bin/rowa-certify check --max-gap ${toString certifyMaxGap} \
      ${cfShowcase.coreJson} \
      ${cfEdge.coreJson} \
      ${cfNum.coreJson} \
      ${cfJson.coreJson} \
      ${cfDeep.coreJson} \
      ${cfMut.coreJson} \
      ${cfPats.coreJson} \
      ${cfMockPure.coreJson} \
      ${cfCrypto.coreJson} \
      ${readmeExampleCoreJson} > "$out"
  '';

  allCertifyChecks = [
    baseCertifyShard
    (mkExtraCertifyShard 0 extraShard0)
    (mkExtraCertifyShard 1 extraShard1)
    (mkExtraCertifyShard 2 extraShard2)
  ];

  # 8. `wasi`: Live WASI 0.3 CLI, filesystem, clocks, RNG, concurrent fibers, sockets & component composition.
  wasiCliCheck = stage2Tc.runComponent {
    name = "rowa-check-wasi-cli";
    wasm = stage2Tc.build {
      name = "wasi-p3-cli";
      src = sources.wasiSrc;
      entry = "tests/e2e/wasi_p3_cli.rowa";
    };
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
  wasiSocketsCheck = stage2Tc.runComponent {
    name = "rowa-check-wasi-sockets";
    wasm = stage2Tc.build {
      name = "wasi-p3-sockets";
      src = sources.wasiSrc;
      entry = "tests/e2e/wasi_p3_sockets.rowa";
    };
    network = true;
  };
  wasiMockComposedCheck = stage2Tc.runComponent {
    name = "rowa-check-wasi-mock-compose";
    wasm = stage2Tc.compose {
      name = "wasi-mock-composed";
      components = [
        (stage2Tc.build {
          name = "wasi-mock-consumer";
          src = sources.wasiSrc;
          entry = "tests/e2e/wasi_mock_consumer.rowa";
        })
        (stage2Tc.build {
          name = "wasi-mock-provider";
          src = sources.wasiSrc;
          entry = "tests/e2e/wasi_mock_provider.rowa";
        })
      ];
    };
  };

  # 9. `http`: Live WASI 0.3 HTTP server, composed middleware, and Rowa HTTP client loopback.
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
  httpServerCwasm = rowaLib.compileCwasm "http-server" httpServerWasm;
  httpComposedCwasm = rowaLib.compileCwasm "http-composed" (
    stage2Tc.compose {
      name = "http-composed";
      components = [
        httpMiddlewareWasm
        httpServerWasm
      ];
    }
  );
  httpClientCwasm = rowaLib.compileCwasm "http-client" (
    stage2Tc.build {
      name = "http-client";
      src = sources.httpSrc;
      entry = "tests/e2e/wasi_p3_http.rowa";
    }
  );

  # 10. `downstream`: External Flake consumer (`ROWA_PATH` + custom `.wit`), templates & `rowa` runner CLI.
  extPkgSrc = pkgs.symlinkJoin {
    name = "rowa-ext-pkg-src";
    paths = [
      (pkgs.writeTextDir "src/mod.rowa" ''
        pub fn banner(topic: String) -> String / {} {
          `[ext:''${topic}]`
        }
      '')
      (pkgs.writeTextDir "src/extra.rowa" ''
        pub fn mulTag(n: Int) -> Int / {} {
          n * 3
        }
      '')
      (pkgs.writeTextDir "src/ping.wit" ''
        package demo:ext@0.1.0;
        interface ping {
          echo-num: func(x: s32) -> s32;
        }
      '')
    ];
  };
  downstreamConsumerSrc = pkgs.writeTextDir "src/main.rowa" ''
    world "wasi:cli/command@0.3.0"

    import { Result(..) } from "std"
    import { println, readFile } from "std/wasi"
    import { Run } from "wasi:cli@0.3.0"
    import { banner } from "ext-lib"
    import { mulTag } from "ext-lib/extra"
    import { Ping } from "ext-lib/ping.wit"

    fn callVirtualPing() -> Int / {} {
      handle {
        Ping.echoNum(14)
      } with {
        Ping.echoNum(x) => resume(x)
      }
    }

    pub impl Run {
      fn run() -> Result<Unit, Unit> {
        let hostDenied = readFile("/etc/hosts").isErr()
        let n = mulTag(callVirtualPing())
        println(`''${banner("ok")}:''${n}:sandbox=''${hostDenied}`)
        Ok(())
      }
    }
  '';
  downstreamWasm = stage2Tc.build {
    name = "downstream-cli";
    src = downstreamConsumerSrc;
    entry = "src/main.rowa";
    deps = {
      ext-lib = extPkgSrc;
    };
  };
  tplDefaultWasm = stage2Tc.build {
    name = "tpl-default-app";
    src = sources.templatesDefaultSrc;
    entry = "src/main.rowa";
  };
  tplDefaultTests = stage2Tc.runComponent {
    name = "tpl-default-tests";
    wasm = stage2Tc.buildTestSuite {
      name = "tpl-default-suite";
      src = sources.templatesDefaultSrc;
    };
  };
  tplHttpWasm = stage2Tc.build {
    name = "tpl-http-service";
    src = sources.templatesHttpSrc;
    entry = "src/server.rowa";
  };
  tplHttpTests = stage2Tc.runComponent {
    name = "tpl-http-tests";
    wasm = stage2Tc.buildTestSuite {
      name = "tpl-http-suite";
      src = sources.templatesHttpSrc;
    };
  };

  # 11. `lsp`: Live `rowac lsp` JSON-RPC 2.0 stdio session E2E.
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
    ${wasmtimeBin} run --allow-precompiled -S p3=y ${rowaLib.wasmFlags} --dir=${sources.lspSrc} --env ROWA_STD_DIR=${sources.lspSrc}/packages/std ${stage2Tc.compilerCwasm} lsp < ${lspRequests} > "$out"
  '';
in
{
  seed = seedTc.runComponent {
    name = "rowa-check-seed";
    wasm = seedJudgeWasm;
    dirs = [
      "${sources.judgeSrc}/bootstrap"
      "${stages}"
    ];
    args = [
      "check"
      "${sources.judgeSrc}/bootstrap"
      "${stages}"
    ];
  };

  arch = stage2Tc.runComponent {
    name = "rowa-check-arch";
    wasm = archSuiteWasm;
    src = sources.archSrc;
  };

  wit =
    if !witParityHolds then
      throw "packages/std/wasi/wit/*.wit drifted from Nix-pinned wasmtime (run 'nix run .#sync-wit')"
    else
      pkgs.emptyFile;

  fmt = stage2Tc.checkFmt {
    src = sources.fmtSrc;
  };

  proof = proofPkg;

  certify = pkgs.runCommand "rowa-check-certify" { } ''
    cat ${lib.escapeShellArgs allCertifyChecks} > "$out"
  '';

  conformance =
    let
      diffLines = map (
        c:
        let
          fnArg = lib.escapeShellArg c.export;
          expLean = lib.escapeShellArg c.expected;
          expWasm = lib.escapeShellArg (
            if (c.isBool or false) then (if c.expected == "true" then "1" else "0") else c.expected
          );
        in
        ''
          test "$(${proofPkg}/bin/rowa-certify eval ${c.target.coreJson} ${fnArg})" = ${expLean}
          test "$(${wasmtimeBin} run ${rowaLib.coreFlags} --invoke ${fnArg} ${c.target.wasm} 2>/dev/null)" = ${expWasm}
        ''
      ) differentialCases;
      coreLines = map (
        c:
        ''
          test "$(${wasmtimeBin} run ${rowaLib.coreFlags} --invoke ${lib.escapeShellArg c.export} ${c.wasm} 2>/dev/null)" = ${lib.escapeShellArg c.expected}
        ''
      ) pureCoreOnlyCases;
    in
    pkgs.runCommand "rowa-check-conformance" { } ''
      ${lib.concatStringsSep "\n" (diffLines ++ coreLines)}
      touch "$out"
    '';

  unit = stage2Tc.runComponent {
    name = "rowa-check-unit";
    wasm = unitSuiteWasm;
    extraDeps = [ failingSuiteCheck ];
  };

  compiler = stage2Tc.runComponent {
    name = "rowa-check-compiler";
    wasm = compilerSuiteWasm;
    src = sources.compilerTestSrc;
  };

  wasi = stage2Tc.runComponent {
    name = "rowa-check-wasi";
    wasm = wasiConcurWasm;
    extraDeps = [
      wasiCliCheck
      wasiSocketsCheck
      wasiMockComposedCheck
    ];
  };

  http = pkgs.runCommand "rowa-check-http" { } ''
    ${wasmtimeBin} serve --allow-precompiled -S p3=y -S cli=y ${rowaLib.wasmFlags} --addr 127.0.0.1:18080 ${httpServerCwasm} >/dev/null 2>&1 &
    ${wasmtimeBin} serve --allow-precompiled -S p3=y -S cli=y ${rowaLib.wasmFlags} --addr 127.0.0.1:18081 ${httpComposedCwasm} >/dev/null 2>&1 &
    ${wasmtimeBin} run --allow-precompiled -S p3=y -S http=y ${rowaLib.wasmFlags} ${httpClientCwasm} direct 127.0.0.1:18080
    ${wasmtimeBin} run --allow-precompiled -S p3=y -S http=y ${rowaLib.wasmFlags} ${httpClientCwasm} composed 127.0.0.1:18081
    touch "$out"
  '';

  downstream =
    pkgs.runCommand "rowa-check-downstream"
      {
        deps = [
          tplDefaultTests
          tplHttpTests
          tplHttpWasm
        ];
      }
      ''
        test "$(${lib.getExe stage2Rowa} run ${downstreamWasm})" = "[ext:ok]:42:sandbox=true"
        test "$(${lib.getExe stage2Rowa} run ${tplDefaultWasm} Flake)" = "Hello, Flake!"
        test "$(cd ${sources.templatesDefaultSrc} && ${lib.getExe stage2Rowa} run src/main.rowa Live)" = "Hello, Live!"
        touch "$out"
      '';

  lsp = stage2Tc.runComponent {
    name = "rowa-check-lsp";
    wasm = lspStdioWasm;
    dirs = [ builtins.storeDir ];
    args = [
      "verify-responses"
      "${sources.lspSrc}"
      "${lspResponses}"
    ];
  };
}
