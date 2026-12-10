# nix/checks.nix — Pure declarative Nix verification DAG (`nix flake check`)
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

  # Pure Nix evaluation-time check: zero escape-hatch tokens across every `*.lean` file under `proof/` (including submodules).
  leanModuleFiles = builtins.filter (p: lib.hasSuffix ".lean" (toString p)) (
    lib.filesystem.listFilesRecursive sources.proofSrc
  );
  proofText = " " + lib.concatMapStringsSep " " builtins.readFile leanModuleFiles + " ";
  proofHasNoSorry =
    builtins.length (
      builtins.split "[^A-Za-z0-9_](sorry|axiom|admit|native_decide|implemented_by|unsafe|extern)[^A-Za-z0-9_]" proofText
    ) == 1;

  # Pure Nix evaluation-time bidirectional drift lock between `proof/Boundary.lean` and `docs/verification.{ja.,}md`.
  boundaryLines = lib.splitString "\n" (builtins.readFile "${sources.proofSrc}/Boundary.lean");
  leanBoundaryIdents = lib.unique (
    lib.naturalSort (
      lib.concatMap (
        line:
        let
          m = builtins.match "^(theorem|def|abbrev|inductive|structure) ([A-Za-z0-9_]+).*" line;
        in
        if m == null then [ ] else [ (builtins.elemAt m 1) ]
      ) boundaryLines
    )
  );
  extractDocBoundaryIdents =
    docPath:
    let
      parts = builtins.split "`Boundary\\.([A-Za-z0-9_]+)`" (builtins.readFile docPath);
    in
    lib.unique (
      lib.naturalSort (map (m: builtins.elemAt m 0) (builtins.filter builtins.isList parts))
    );
  jaBoundaryIdents = extractDocBoundaryIdents "${sources.verificationDocsSrc}/docs/verification.ja.md";
  enBoundaryIdents = extractDocBoundaryIdents "${sources.verificationDocsSrc}/docs/verification.md";
  missingInJa = lib.subtractLists jaBoundaryIdents leanBoundaryIdents;
  extraInJa = lib.subtractLists leanBoundaryIdents jaBoundaryIdents;
  missingInEn = lib.subtractLists enBoundaryIdents leanBoundaryIdents;
  extraInEn = lib.subtractLists leanBoundaryIdents enBoundaryIdents;
  docBoundarySyncHolds =
    leanBoundaryIdents != [ ]
    && missingInJa == [ ]
    && extraInJa == [ ]
    && missingInEn == [ ]
    && extraInEn == [ ];

  proofPkg =
    if !proofHasNoSorry then
      throw "proof/*.lean contains a forbidden sorry, axiom, or admit"
    else if !docBoundarySyncHolds then
      throw (
        "Boundary.lean <-> docs/verification.{ja.,}md drift detected: "
        + "missingInJa=${builtins.toJSON missingInJa} extraInJa=${builtins.toJSON extraInJa} "
        + "missingInEn=${builtins.toJSON missingInEn} extraInEn=${builtins.toJSON extraInEn}"
      )
    else
      pkgs.runCommandCC "rowa-check-proof" { nativeBuildInputs = [ pkgs.lean4 ]; } ''
        export HOME="$TMPDIR"
        cp -r ${sources.proofSrc} work && chmod -R u+w work && cd work
        lake build Soundness Boundary rowa-certify
        mkdir -p "$out/bin"
        cp .lake/build/bin/rowa-certify "$out/bin/rowa-certify"
      '';

  # Pure Nix extraction and verification of ```rowa``` examples in `README.{md,ja.md}`.
  extractRowaBlocks =
    mdPath:
    let
      afterOpen = lib.tail (lib.splitString "```rowa\n" (builtins.readFile mdPath));
    in
    map (seg: builtins.head (lib.splitString "\n```" seg)) afterOpen;
  enReadmeBlocks = extractRowaBlocks "${sources.readmeDocsSrc}/README.md";
  jaReadmeBlocks = extractRowaBlocks "${sources.readmeDocsSrc}/README.ja.md";
  readmeExampleCode =
    if enReadmeBlocks == [ ] || enReadmeBlocks != jaReadmeBlocks then
      throw "README.md and README.ja.md must contain identical ```rowa``` code blocks"
    else
      (lib.concatStringsSep "\n\n" enReadmeBlocks) + "\n";
  readmeExampleSrc = pkgs.writeTextDir "readme_example.rowa" readmeExampleCode;
  readmeExampleFmt = stage2Tc.checkFmt {
    name = "rowa-check-readme-fmt";
    src = readmeExampleSrc;
  };
  readmeExampleWasm = stage2Tc.build {
    name = "readme-example";
    src = readmeExampleSrc;
    entry = "readme_example.rowa";
  };
  readmeExampleCoreJson = stage2Tc.dumpCore {
    name = "readme-example";
    src = readmeExampleSrc;
    entry = "readme_example.rowa";
  };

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

  workspaceDeps = {
    rowac = sources.rowacPkgSrc;
    rowa = sources.rowaPkgSrc;
  };
  fmtUnitWasm = stage2Tc.buildTestSuite {
    name = "fmt-unit";
    src = sources.compilerTestSrc;
    targets = [ "tests/compiler/fmt.rowa" ];
    deps = workspaceDeps;
  };
  fmtUnitCheck = stage2Tc.runComponent {
    name = "rowa-check-fmt-unit";
    wasm = fmtUnitWasm;
  };
  soundnessWasm = stage2Tc.build {
    name = "compiler-soundness";
    src = sources.compilerTestSrc;
    entry = "tests/compiler/soundness.rowa";
    deps = workspaceDeps;
  };

  webappWasm = stage2Tc.build {
    name = "webapp";
    src = sources.wasiSrc;
    entry = "examples/webapp/app.rowa";
  };
  wtShowcaseWasm = stage2Tc.build {
    name = "wt-showcase";
    src = sources.wasiSrc;
    entry = "examples/showcase.rowa";
  };
  wtEdgeWasm = stage2Tc.build {
    name = "wt-edge";
    src = sources.wasiSrc;
    entry = "tests/unit/edge_cases.rowa";
  };
  wtNumWasm = stage2Tc.build {
    name = "wt-num";
    src = sources.wasiSrc;
    entry = "tests/unit/primitives_num.rowa";
  };
  wtJsonWasm = stage2Tc.build {
    name = "wt-json";
    src = sources.wasiSrc;
    entry = "tests/unit/json.rowa";
  };
  wtDeepWasm = stage2Tc.build {
    name = "wt-deep";
    src = sources.wasiSrc;
    entry = "tests/unit/deep_effects.rowa";
  };
  wtConcurWasm = stage2Tc.build {
    name = "wt-concur";
    src = sources.wasiSrc;
    entry = "tests/unit/async_concur.rowa";
  };
  wtMutWasm = stage2Tc.build {
    name = "wt-mut";
    src = sources.wasiSrc;
    entry = "tests/unit/local_mut_loops.rowa";
  };
  wtPatsWasm = stage2Tc.build {
    name = "wt-pats";
    src = sources.wasiSrc;
    entry = "tests/unit/rich_patterns.rowa";
  };
  wtMockPureWasm = stage2Tc.build {
    name = "wt-mock-pure";
    src = sources.wasiSrc;
    entry = "tests/unit/wasi_clocks_random.rowa";
  };
  wtCryptoWasm = stage2Tc.build {
    name = "wt-crypto";
    src = sources.wasiSrc;
    entry = "tests/unit/crypto_encoding.rowa";
  };
  wtWasiMockFullWasm = stage2Tc.build {
    name = "wt-wasi-mock-full";
    src = sources.unitSrc;
    entry = "tests/unit/wasi_mock.rowa";
  };

  # Canonical Core IR JSON dumps (`rowac dump-core`) for Lean translation validation & differential conformance
  compilerCoreJson = stage2Tc.dumpCore {
    name = "rowac-self";
    src = sources.compilerSrc;
    entry = "packages/rowac/main.rowa";
  };
  rowaCliCoreJson = stage2Tc.dumpCore {
    name = "rowa-cli";
    src = sources.rowaCliSrc;
    entry = "packages/rowa/main.rowa";
    deps = {
      rowac = sources.rowacPkgSrc;
    };
  };
  showcaseCoreJson = stage2Tc.dumpCore {
    name = "showcase";
    src = sources.wasiSrc;
    entry = "examples/showcase.rowa";
  };
  edgeCoreJson = stage2Tc.dumpCore {
    name = "edge-cases";
    src = sources.wasiSrc;
    entry = "tests/unit/edge_cases.rowa";
  };
  numCoreJson = stage2Tc.dumpCore {
    name = "primitives-num";
    src = sources.wasiSrc;
    entry = "tests/unit/primitives_num.rowa";
  };
  deepCoreJson = stage2Tc.dumpCore {
    name = "deep-effects";
    src = sources.wasiSrc;
    entry = "tests/unit/deep_effects.rowa";
  };
  mutCoreJson = stage2Tc.dumpCore {
    name = "local-mut-loops";
    src = sources.wasiSrc;
    entry = "tests/unit/local_mut_loops.rowa";
  };
  patsCoreJson = stage2Tc.dumpCore {
    name = "rich-patterns";
    src = sources.wasiSrc;
    entry = "tests/unit/rich_patterns.rowa";
  };
  mockPureCoreJson = stage2Tc.dumpCore {
    name = "wasi-mock-pure";
    src = sources.wasiSrc;
    entry = "tests/unit/wasi_clocks_random.rowa";
  };
  cryptoCoreJson = stage2Tc.dumpCore {
    name = "crypto-encoding";
    src = sources.wasiSrc;
    entry = "tests/unit/crypto_encoding.rowa";
  };
  mockFullCoreJson = stage2Tc.dumpCore {
    name = "wasi-mock-full";
    src = sources.unitSrc;
    entry = "tests/unit/wasi_mock.rowa";
  };

  coreExportsCheck = stage2Tc.verifyCoreExports {
    name = "rowa-check-core-wasm";
    cases = [
      {
        wasm = wtShowcaseWasm;
        export = "demoClosuresAndRec";
        expected = "140";
      }
      {
        wasm = wtEdgeWasm;
        export = "testHigherOrderEffect";
        expected = "45";
      }
      {
        wasm = wtNumWasm;
        export = "testDirectInt64";
        expected = "7000000000042";
      }
      {
        wasm = wtNumWasm;
        export = "testDirectFloat";
        expected = "6.25";
      }
      {
        wasm = wtJsonWasm;
        export = "testWasmtimeNativeChecksum";
        expected = "164";
      }
      {
        wasm = wtDeepWasm;
        export = "testWasmtimeDeepEffects";
        expected = "42";
      }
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
  };

  conformanceCases = [
    {
      coreJson = showcaseCoreJson;
      wasm = wtShowcaseWasm;
      export = "demoClosuresAndRec";
      expected = "140";
    }
    {
      coreJson = edgeCoreJson;
      wasm = wtEdgeWasm;
      export = "testHigherOrderEffect";
      expected = "45";
    }
    {
      coreJson = edgeCoreJson;
      wasm = wtEdgeWasm;
      export = "testMiddlewareForwarding";
      expected = "73";
    }
    {
      coreJson = numCoreJson;
      wasm = wtNumWasm;
      export = "testDirectInt64";
      expected = "7000000000042";
    }
    {
      coreJson = numCoreJson;
      wasm = wtNumWasm;
      export = "testDirectFloat";
      expected = "6.25";
    }
    {
      coreJson = numCoreJson;
      wasm = wtNumWasm;
      export = "testLosslessInt32AndOpPolyBool";
      isBool = true;
      expected = "true";
    }
    {
      coreJson = deepCoreJson;
      wasm = wtDeepWasm;
      export = "testWasmtimeDeepEffects";
      expected = "42";
    }
    {
      coreJson = deepCoreJson;
      wasm = wtDeepWasm;
      export = "testScopedMutMultiShotBool";
      isBool = true;
      expected = "true";
    }
    {
      coreJson = deepCoreJson;
      wasm = wtDeepWasm;
      export = "testOpenVariantErrorUnionBool";
      isBool = true;
      expected = "true";
    }
    {
      coreJson = deepCoreJson;
      wasm = wtDeepWasm;
      export = "testModelCheckerInterleavingsBool";
      isBool = true;
      expected = "true";
    }
    {
      coreJson = deepCoreJson;
      wasm = wtDeepWasm;
      export = "testLexicalScopedMaskBool";
      isBool = true;
      expected = "true";
    }
    {
      coreJson = mutCoreJson;
      wasm = wtMutWasm;
      export = "testUserDefinedCombinatorBool";
      isBool = true;
      expected = "true";
    }
    {
      coreJson = patsCoreJson;
      wasm = wtPatsWasm;
      export = "testRichPatternsBool";
      isBool = true;
      expected = "true";
    }
    {
      coreJson = mockPureCoreJson;
      wasm = wtMockPureWasm;
      export = "testPureVirtualKitConformanceBool";
      isBool = true;
      expected = "true";
    }
    {
      coreJson = cryptoCoreJson;
      wasm = wtCryptoWasm;
      export = "testCryptoConformanceSmokeBool";
      isBool = true;
      expected = "true";
    }
  ];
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
  wasiSocketsWasm = stage2Tc.build {
    name = "wasi-p3-sockets";
    src = sources.wasiSrc;
    entry = "tests/e2e/wasi_p3_sockets.rowa";
  };
  wasiSocketsCheck = stage2Tc.runComponent {
    name = "rowa-check-wasi-sockets";
    wasm = wasiSocketsWasm;
    network = true;
  };
  wasiMockProviderWasm = stage2Tc.build {
    name = "wasi-mock-provider";
    src = sources.wasiSrc;
    entry = "tests/e2e/wasi_mock_provider.rowa";
  };
  wasiMockConsumerWasm = stage2Tc.build {
    name = "wasi-mock-consumer";
    src = sources.wasiSrc;
    entry = "tests/e2e/wasi_mock_consumer.rowa";
  };
  wasiMockComposedWasm = stage2Tc.compose {
    name = "wasi-mock-composed";
    components = [
      wasiMockConsumerWasm
      wasiMockProviderWasm
    ];
  };
  wasiMockComposedCheck = stage2Tc.runComponent {
    name = "rowa-check-wasi-mock-compose";
    wasm = wasiMockComposedWasm;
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

  httpServerCwasm = rowaLib.compileCwasm "http-server" httpServerWasm;
  httpComposedCwasm = rowaLib.compileCwasm "http-composed" httpComposedWasm;

  # End-to-end downstream Flake consumer, `ROWA_PATH`, and `HostExec` `rowa` CLI verification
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
  # Upper bound on tier C: locked to 0 (`Boundary.theorem_zero_gap_assumptions`).
  certifyMaxGap = 0;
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

  proof = proofPkg;

  certify = pkgs.runCommand "rowa-check-certify" { } ''
    ${proofPkg}/bin/rowa-certify check --max-gap ${toString certifyMaxGap} \
      ${compilerCoreJson} \
      ${rowaCliCoreJson} \
      ${showcaseCoreJson} \
      ${edgeCoreJson} \
      ${numCoreJson} \
      ${deepCoreJson} \
      ${mutCoreJson} \
      ${patsCoreJson} \
      ${mockPureCoreJson} \
      ${cryptoCoreJson} \
      ${mockFullCoreJson} \
      ${readmeExampleCoreJson}
    touch "$out"
  '';

  conformance =
    let
      lines = map (
        c:
        let
          fnArg = lib.escapeShellArg c.export;
          expLean = lib.escapeShellArg c.expected;
          expWasm = lib.escapeShellArg (
            if (c.isBool or false) then (if c.expected == "true" then "1" else "0") else c.expected
          );
        in
        ''
          test "$(${proofPkg}/bin/rowa-certify eval ${c.coreJson} ${fnArg})" = ${expLean}
          test "$(${wasmtimeBin} run ${rowaLib.coreFlags} --invoke ${fnArg} ${c.wasm} 2>/dev/null)" = ${expWasm}
        ''
      ) conformanceCases;
    in
    pkgs.runCommand "rowa-check-conformance" { } ''
      ${lib.concatStringsSep "\n" lines}
      touch "$out"
    '';

  wit =
    if !witParityHolds then
      throw "packages/std/wasi/wit/*.wit drifted from Nix-pinned wasmtime (run 'nix run .#sync-wit')"
    else
      pkgs.emptyFile;

  fmt = stage2Tc.checkFmt {
    src = sources.fmtSrc;
  };

  unit = stage2Tc.runComponent {
    name = "rowa-check-unit";
    wasm = unitSuiteWasm;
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
          readmeExampleFmt
          readmeExampleWasm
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
