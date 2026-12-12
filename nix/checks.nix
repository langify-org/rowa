# nix/checks.nix — Orthogonal declarative verification DAG (`nix flake check`)
#
# External-judge taxonomy (zero self-authored unit/regression suites; see `PHILOSOPHY.md` & `docs/verification.md`):
# - `seed`:        Bootstrap judge (`bootstrap/seed.rowa`), 3-stage fixed point (`stage2 == stage3`), and external `sha256sum` parity
# - `arch`:        Pure Rowa repository architecture, 95 single-use intrinsics, layer DAGs & bilingual doc lock (`bootstrap/arch.rowa`)
# - `wit`:         Byte-for-byte parity with Nix-pinned upstream Wasmtime WASI 0.3 `.wit` definitions
# - `fmt`:         Idempotent formatting across all `.rowa` sources (`rowac fmt --check`)
# - `proof`:       Lean 4 mechanized soundness metatheory (`0 sorry`), `Boundary.lean` type lock, and `rowa-certify`
# - `certify`:     100% repository-wide Lean 4 kernel translation validation (`rowa-certify check --max-gap 0`)
# - `conformance`: Differential conformance (`Eval.lean` oracle == Wasmtime Core Wasm 3.0) across `examples/` and the pure verification core
# - `verify`:      `*.spec.rowa` observational refinement (`rowac verify`, zero authority) + Lean certification of contracts & verification core
# - `http`:        Live Wasmtime WASI 0.3 HTTP server & `rowac compose` middleware verified via external `curl`
# - `downstream`:  External Flake consumer (`ROWA_PATH` + custom `.wit`), starter templates (`checkFmt` + `certify`), and live `rowa run`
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
  curlBin = lib.getExe pkgs.curl;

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

  # 4. `arch`: Pure Rowa repository architecture, import-DAG, intrinsic-confinement & bilingual doc judge.
  archJudgeWasm = stage2Tc.build {
    name = "arch-judge";
    src = sources.archSrc;
    entry = "bootstrap/arch.rowa";
    deps = workspaceDeps;
  };

  # 5. `certify` & `conformance`: 100% repository-wide Core IR `C(gap) = 0` certification & `Eval.lean == Wasmtime`.
  extractRowaBlocks =
    mdPath:
    let
      afterOpen = lib.tail (lib.splitString "```rowa\n" (builtins.readFile mdPath));
    in
    map (seg: builtins.head (lib.splitString "\n```" seg)) afterOpen;
  readmeExampleSrc = pkgs.writeTextDir "readme_example.rowa" (
    (lib.concatStringsSep "\n\n" (extractRowaBlocks "${sources.readmeDocsSrc}/README.md")) + "\n"
  );

  # Anchor importing every documented public `"std*"` entrypoint so all on-demand `std/` modules
  # (`encoding/*`, `crypto/*`, `wasi/*`, `wasi/mock/*`) are continuously certified in Lean 4.
  stdSurfaceSrc = pkgs.writeTextDir "std_surface.rowa" ''
    import { ByteSeq, Deque, Map, Set } from "std"
    import { hexEncode } from "std/encoding/hex"
    import { base64Encode } from "std/encoding/base64"
    import { Json } from "std/encoding/json"
    import { ctEq } from "std/crypto/subtle"
    import { sha256 } from "std/crypto/sha256"
    import { hmacSha256 } from "std/crypto/hmac"
    import { hkdfSha256 } from "std/crypto/hkdf"
    import { xchacha20Poly1305Seal } from "std/crypto/chacha20poly1305"
    import { Gen, assume, withSize, withSeed, genBool, genRange, genIntRange, genSmallKey, genInt, genInt64, genFloat, genAsciiString, genBytes, genOpt, genResult, genArray, checkGenEquiv, checkProp, checkDiff } from "std/verify"
    import { println } from "std/wasi"
    import { specText } from "std/wasi/http"
    import { ipv4 } from "std/wasi/sockets"
    import { withVirtualClock, withMemFs, withMockHttp, withMockSockets } from "std/wasi/mock"

    pub fn stdSurfaceAnchor() -> Int / {} { 0 }
  '';

  buildConformanceTarget =
    name: entry: {
      inherit name entry;
      src = sources.conformanceSrc;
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
  cfPatterns = buildConformanceTarget "effect-patterns" "examples/effect_patterns.rowa";

  differentialTargets = [
    cfShowcase
    cfPatterns
  ];

  compilerSdkCertifyEntries = [
    "packages/rowac/main.rowa"
    "packages/rowa/main.rowa"
    "bootstrap/seed.rowa"
    "bootstrap/arch.rowa"
  ];
  userCertifyEntries = [
    "examples/http_service/server.rowa"
    "examples/http_service/middleware.rowa"
    "examples/webapp/app.rowa"
    "examples/webapp/app_virtual.rowa"
    "templates/default/src/main.rowa"
    "templates/http-service/src/server.rowa"
  ];

  readmeExampleCoreJson = stage2Tc.dumpCore {
    name = "readme-example";
    src = readmeExampleSrc;
    entry = "readme_example.rowa";
  };
  stdSurfaceCoreJson = stage2Tc.dumpCore {
    name = "std-surface";
    src = stdSurfaceSrc;
    entry = "std_surface.rowa";
  };
  compilerSdkUnifiedCoreJson = stage2Tc.dumpCore {
    name = "rowa-compiler-sdk-unified";
    src = sources.certifyRepoSrc;
    entries = compilerSdkCertifyEntries;
    deps = workspaceDeps;
  };
  userUnifiedCoreJson = stage2Tc.dumpCore {
    name = "rowa-user-unified";
    src = sources.certifyRepoSrc;
    entries = userCertifyEntries;
    deps = workspaceDeps;
  };

  # Upper bound on tier C: locked to 0 (`Boundary.theorem_zero_gap_assumptions`).
  certifyMaxGap = 0;

  baseCertifyShard = pkgs.runCommand "rowa-check-certify-base" { } ''
    ${proofPkg}/bin/rowa-certify check --max-gap ${toString certifyMaxGap} \
      ${stdSurfaceCoreJson} \
      ${cfShowcase.coreJson} \
      ${cfPatterns.coreJson} \
      ${readmeExampleCoreJson} > "$out"
  '';

  compilerSdkCertifyShard = pkgs.runCommand "rowa-check-certify-compiler-sdk" { } ''
    ${proofPkg}/bin/rowa-certify check --max-gap ${toString certifyMaxGap} \
      ${compilerSdkUnifiedCoreJson} > "$out"
  '';

  userCertifyShard = pkgs.runCommand "rowa-check-certify-user" { } ''
    ${proofPkg}/bin/rowa-certify check --max-gap ${toString certifyMaxGap} \
      ${userUnifiedCoreJson} > "$out"
  '';

  allCertifyChecks = [
    baseCertifyShard
    compilerSdkCertifyShard
    userCertifyShard
    verifyCertifyShard
  ];

  # `Eval.lean` reference oracle == Wasmtime (`rowa run`) over every 0-argument public export.
  mkConformance =
    name: targets:
    let
      checkTargetLines = map (t: ''
        expected="$TMPDIR/${t.name}.expected"
        actual="$TMPDIR/${t.name}.actual"
        ${proofPkg}/bin/rowa-certify eval-exports ${t.coreJson} > "$expected"
        test -s "$expected"
        (cd ${t.src} && ROWA_STD_DIR=${stage2Tc.stdDir} ${lib.getExe stage2Rowa} run ${lib.escapeShellArg t.entry}) > "$actual"
        ${pkgs.diffutils}/bin/diff -u "$expected" "$actual"
      '') targets;
    in
    pkgs.runCommand name
      {
        deps = map (t: t.wasm) targets;
      }
      ''
        ${lib.concatStringsSep "\n" checkTargetLines}
        touch "$out"
      '';

  # 8. `verify`: `*.spec.rowa` observational refinement (`spec.rowa ⊒ impl.rowa`) closing the chain
  # `spec.rowa ⊒ impl.rowa ⊒ Eval.lean ⊒ Wasmtime`. The contracts and their impls share one tree with
  # the std root (`--std packages/std`) so std contracts never load a second copy of their own module.
  specVerifySrc = sources.compilerSrc;
  specVerifyStd = "packages/std";
  specVerifyTargets = [
    "packages/std"
    "packages/rowac"
  ];
  # (a) Zero-authority WASI 0.3 verification component (`rowac verify`), full trial budget.
  verifyRun = stage2Tc.verify {
    name = "rowa-check-verify-run";
    src = specVerifySrc;
    std = specVerifyStd;
    targets = specVerifyTargets;
  };
  # (b)+(c) Pure verification core (`rowac verify --core-source`): Lean-certified and differentially
  # executed by `Eval.lean` vs Wasmtime on a reduced, fixed-seed trial budget.
  verifyCoreDir = stage2Tc.verifyCoreSource {
    name = "rowa-verify-core-src";
    src = specVerifySrc;
    std = specVerifyStd;
    targets = specVerifyTargets;
    trials = 4;
    seed = 42;
  };
  verifyCoreTarget = {
    name = "verify-core";
    entry = "verify_core.rowa";
    src = verifyCoreDir;
    wasm = stage2Tc.build {
      name = "verify-core";
      src = verifyCoreDir;
      entry = "verify_core.rowa";
    };
    coreJson = stage2Tc.dumpCore {
      name = "verify-core";
      src = verifyCoreDir;
      entry = "verify_core.rowa";
    };
  };
  specContractCoreJsons = map (
    p:
    stage2Tc.dumpCore {
      name = "spec-${lib.replaceStrings [ "/" "." ] [ "-" "-" ] p}";
      src = specVerifySrc;
      std = specVerifyStd;
      entry = p;
    }
  ) sources.specContracts;
  verifyCertifyShard = pkgs.runCommand "rowa-check-certify-verify" { } ''
    ${proofPkg}/bin/rowa-certify check --max-gap ${toString certifyMaxGap} \
      ${lib.escapeShellArgs specContractCoreJsons} \
      ${verifyCoreTarget.coreJson} > "$out"
  '';

  extStdOracleSrc = pkgs.writeTextDir "ext_std_oracle.rowa" ''
    world "wasi:cli/command@0.3.0"

    import { Result(..), Step(..), loop } from "std"
    import { getArgs, println } from "std/wasi"
    import { Run } from "wasi:cli@0.3.0"
    import { hexEncode, hexDecodeLower } from "std/encoding/hex"
    import { base64Encode, base64UrlEncode, base64Decode, base64UrlDecode } from "std/encoding/base64"
    import { sha256Hex } from "std/crypto/sha256"
    import { hmacSha256 } from "std/crypto/hmac"
    import { hkdfSha256 } from "std/crypto/hkdf"
    import { chacha20Poly1305Seal, chacha20Poly1305Open } from "std/crypto/chacha20poly1305"

    fn mustUnhex(s: String) -> Bytes / {} {
      match hexDecodeLower(s) {
        Ok(b) => b,
        Err(_) => Bytes.empty()
      }
    }

    fn parseNat(s: String) -> Int / {} {
      let bs = s.toBytes()
      let mut acc = 0
      let mut i = 0
      loop((), fn(_) => {
          if i >= bs.len() {
            Done(())
          } else {
            acc = acc * 10 + (bs.at(i) - 48)
            i = i + 1
            Next(())
          }
      })
      acc
    }

    pub impl Run {
      fn run() -> Result<Unit, Unit> {
        let args = getArgs()
        let cmd = if args.len() > 1 { args[1] } else { "" }
        if cmd == "base64" {
          let b = mustUnhex(args[2])
          let enc = base64Encode(b)
          match base64Decode(enc) {
            Ok(dec) => if dec == b { println(enc); Ok(()) } else { Err(()) },
            Err(_) => Err(())
          }
        } else if cmd == "base64url" {
          let b = mustUnhex(args[2])
          let enc = base64UrlEncode(b)
          match base64UrlDecode(enc) {
            Ok(dec) => if dec == b { println(enc); Ok(()) } else { Err(()) },
            Err(_) => Err(())
          }
        } else if cmd == "sha256" {
          println(sha256Hex(mustUnhex(args[2])))
          Ok(())
        } else if cmd == "hmac" {
          println(hexEncode(hmacSha256(mustUnhex(args[2]), mustUnhex(args[3]))))
          Ok(())
        } else if cmd == "hkdf" {
          match hkdfSha256(mustUnhex(args[2]), mustUnhex(args[3]), mustUnhex(args[4]), parseNat(args[5])) {
            Ok(okm) => { println(hexEncode(okm)); Ok(()) },
            Err(_) => Err(())
          }
        } else if cmd == "aead-seal" {
          match chacha20Poly1305Seal(mustUnhex(args[2]), mustUnhex(args[3]), mustUnhex(args[4]), mustUnhex(args[5])) {
            Ok(ct) => { println(hexEncode(ct)); Ok(()) },
            Err(_) => Err(())
          }
        } else if cmd == "aead-open" {
          match chacha20Poly1305Open(mustUnhex(args[2]), mustUnhex(args[3]), mustUnhex(args[4]), mustUnhex(args[5])) {
            Ok(pt) => { println(hexEncode(pt)); Ok(()) },
            Err(_) => Err(())
          }
        } else {
          Err(())
        }
      }
    }
  '';
  extStdOracleWasm = stage2Tc.build {
    name = "ext-std-oracle";
    src = extStdOracleSrc;
    entry = "ext_std_oracle.rowa";
  };
  extStdOracleCwasm = rowaLib.compileCwasm "ext-std-oracle" extStdOracleWasm;
  extCryptoOracle =
    let
      pyEnv = pkgs.python3.withPackages (ps: [ ps.cryptography ]);
    in
    pkgs.runCommand "rowa-check-ext-crypto-oracle" { } ''
      ${pyEnv}/bin/python3 - <<'PY'
      import base64
      import hashlib
      import hmac
      import subprocess
      from cryptography.hazmat.primitives import hashes
      from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
      from cryptography.hazmat.primitives.kdf.hkdf import HKDF

      def run_rowa(*args):
          cmd = [
              "${wasmtimeBin}", "run", "--allow-precompiled",
              "-S", "p3=y",
              *("${rowaLib.wasmFlags}".split()),
              "${extStdOracleCwasm}",
              *args,
          ]
          return subprocess.check_output(cmd, text=True).strip()

      def gen_bytes(n, seed):
          return bytes(((i * 73 + seed * 31 + 19) ^ (i >> 1)) & 0xFF for i in range(n))

      lengths = [0, 1, 2, 3, 4, 31, 55, 56, 63, 64, 65, 131]
      samples = [(f"len={n}", gen_bytes(n, n)) for n in lengths]
      samples.append(("sweep-00-ff", bytes(range(256))))

      for label, data in samples:
          hx = data.hex()

          # Base64 & Base64url vs coreutils base64 + Python
          exp_b64 = subprocess.check_output(["${pkgs.coreutils}/bin/base64", "-w0"], input=data).decode()
          assert exp_b64 == base64.b64encode(data).decode(), f"base64 ref mismatch ({label})"
          got_b64 = run_rowa("base64", hx)
          assert got_b64 == exp_b64, f"base64 mismatch ({label}): {got_b64} != {exp_b64}"

          exp_b64u = base64.urlsafe_b64encode(data).decode().rstrip("=")
          got_b64u = run_rowa("base64url", hx)
          assert got_b64u == exp_b64u, f"base64url mismatch ({label}): {got_b64u} != {exp_b64u}"

          # SHA-256 vs coreutils sha256sum + hashlib
          exp_sha = subprocess.check_output(["${pkgs.coreutils}/bin/sha256sum"], input=data).decode().split()[0]
          assert exp_sha == hashlib.sha256(data).hexdigest(), f"sha256 ref mismatch ({label})"
          got_sha = run_rowa("sha256", hx)
          assert got_sha == exp_sha, f"sha256 mismatch ({label}): {got_sha} != {exp_sha}"

          # HMAC-SHA256 across matching key lengths (short & >64B hashed key)
          key = gen_bytes(len(data), len(data) + 7)
          exp_hmac = hmac.new(key, data, hashlib.sha256).hexdigest()
          got_hmac = run_rowa("hmac", key.hex(), hx)
          assert got_hmac == exp_hmac, f"hmac mismatch ({label}): {got_hmac} != {exp_hmac}"

          # HKDF-SHA256 (both empty salt and non-empty salt)
          for salt in (b"", gen_bytes(13, len(data) + 3)):
              info = gen_bytes(10, len(data) + 11)
              out_len = 42 if len(data) != 0 else 0
              exp_hkdf = HKDF(algorithm=hashes.SHA256(), length=out_len, salt=salt or None, info=info).derive(data).hex()
              got_hkdf = run_rowa("hkdf", salt.hex(), hx, info.hex(), str(out_len))
              assert got_hkdf == exp_hkdf, f"hkdf mismatch ({label}): {got_hkdf} != {exp_hkdf}"

          # ChaCha20-Poly1305 AEAD seal & open vs OpenSSL-backed cryptography
          aead_key = gen_bytes(32, len(data) + 17)
          nonce = gen_bytes(12, len(data) + 23)
          aad = gen_bytes(12, len(data) + 29)
          exp_ct = ChaCha20Poly1305(aead_key).encrypt(nonce, data, aad)
          got_ct_hex = run_rowa("aead-seal", aead_key.hex(), nonce.hex(), aad.hex(), hx)
          assert got_ct_hex == exp_ct.hex(), f"aead-seal mismatch ({label})"
          got_pt_hex = run_rowa("aead-open", aead_key.hex(), nonce.hex(), aad.hex(), got_ct_hex)
          assert got_pt_hex == hx, f"aead-open mismatch ({label})"

      print(f"extCryptoOracle: {len(samples)} dynamic inputs verified against coreutils & OpenSSL/cryptography")
      PY
      echo "extCryptoOracle: ok" > "$out"
    '';

  # 6. `http`: Live WASI 0.3 HTTP server & composed middleware verified via external `curl`.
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

  # 7. `downstream`: External Flake consumer (`ROWA_PATH` + custom `.wit`), templates & `rowa run`.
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
  stage2Certify = rowaLib.mkCertify {
    tc = stage2Tc;
    inherit proofPkg;
  };
  downstreamCertify = stage2Certify {
    name = "downstream-certify";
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
  tplDefaultFmt = stage2Tc.checkFmt {
    name = "tpl-default-fmt";
    src = sources.templatesDefaultSrc;
  };
  tplDefaultCertify = stage2Certify {
    name = "tpl-default-certify";
    src = sources.templatesDefaultSrc;
    entry = "src/main.rowa";
  };
  tplHttpWasm = stage2Tc.build {
    name = "tpl-http-service";
    src = sources.templatesHttpSrc;
    entry = "src/server.rowa";
  };
  tplHttpFmt = stage2Tc.checkFmt {
    name = "tpl-http-fmt";
    src = sources.templatesHttpSrc;
  };
  tplHttpCertify = stage2Certify {
    name = "tpl-http-certify";
    src = sources.templatesHttpSrc;
    entry = "src/server.rowa";
  };
in
{
  seed =
    let
      judgeRun = seedTc.runComponent {
        name = "rowa-check-seed-judge";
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
    in
    pkgs.runCommand "rowa-check-seed" { deps = [ judgeRun ]; } ''
      extHash="$(${pkgs.coreutils}/bin/sha256sum ${sources.judgeSrc}/bootstrap/rowac.wasm | ${pkgs.coreutils}/bin/cut -d' ' -f1)"
      recHash="$(${pkgs.coreutils}/bin/cut -d' ' -f1 ${sources.judgeSrc}/bootstrap/SEED_SHA256)"
      test "$extHash" = "$recHash"
      touch "$out"
    '';

  arch = stage2Tc.runComponent {
    name = "rowa-check-arch";
    wasm = archJudgeWasm;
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

  conformance = mkConformance "rowa-check-conformance" (differentialTargets ++ [ verifyCoreTarget ]);

  verify =
    pkgs.runCommand "rowa-check-verify"
      {
        deps = [
          verifyCoreTarget.wasm
          extCryptoOracle
        ];
      }
      ''
        cat ${verifyRun} ${verifyCertifyShard} ${extCryptoOracle} > "$out"
      '';

  http = pkgs.runCommand "rowa-check-http" { } ''
    ${wasmtimeBin} serve --allow-precompiled -S p3=y -S cli=y ${rowaLib.wasmFlags} --addr 127.0.0.1:18080 ${httpServerCwasm} >/dev/null 2>&1 &
    SRV1=$!
    ${wasmtimeBin} serve --allow-precompiled -S p3=y -S cli=y ${rowaLib.wasmFlags} --addr 127.0.0.1:18081 ${httpComposedCwasm} >/dev/null 2>&1 &
    SRV2=$!
    trap 'kill $SRV1 $SRV2 2>/dev/null || true' EXIT

    i=0
    until ${curlBin} -fsS http://127.0.0.1:18080/health >/dev/null 2>&1 && ${curlBin} -fsS http://127.0.0.1:18081/health >/dev/null 2>&1; do
      i=$((i + 1))
      if [ "$i" -ge 80 ]; then
        echo "✗ timed out waiting for wasmtime serve on :18080 / :18081" >&2
        exit 1
      fi
      sleep 0.05
    done

    test "$(${curlBin} -fsS http://127.0.0.1:18080/health)" = "ok:rowa-wasi03"
    ${curlBin} -fsS -H "x-rowa-tag: curl-p3" "http://127.0.0.1:18080/json?mode=live" | ${pkgs.gnugrep}/bin/grep -q '"tag":"curl-p3"'
    ${curlBin} -fsS -X POST --data "rowa+wasi03" http://127.0.0.1:18080/echo | ${pkgs.gnugrep}/bin/grep -q '"echo":"rowa+wasi03"'
    ${curlBin} -fsS http://127.0.0.1:18080/parallel | ${pkgs.gnugrep}/bin/grep -q '"cubes":\[8,27,64\]'
    test "$(${curlBin} -s -o /dev/null -w '%{http_code}' http://127.0.0.1:18080/nope)" = "404"

    ${curlBin} -fsSi http://127.0.0.1:18081/health | ${pkgs.gnugrep}/bin/grep -qi 'x-rowa-middleware: active'
    test "$(${curlBin} -s -o /dev/null -w '%{http_code}' http://127.0.0.1:18081/forbidden)" = "403"
    test "$(${curlBin} -s -o /dev/null -w '%{http_code}' http://127.0.0.1:18081/admin/panel)" = "403"
    touch "$out"
  '';

  downstream =
    pkgs.runCommand "rowa-check-downstream"
      {
        deps = [
          downstreamCertify
          tplDefaultFmt
          tplDefaultCertify
          tplHttpFmt
          tplHttpCertify
          tplHttpWasm
        ];
      }
      ''
        test "$(${lib.getExe stage2Rowa} run ${downstreamWasm})" = "[ext:ok]:42:sandbox=true"
        test "$(${lib.getExe stage2Rowa} run ${tplDefaultWasm} Flake)" = "Hello, Flake!"
        test "$(cd ${sources.templatesDefaultSrc} && ${lib.getExe stage2Rowa} run src/main.rowa Live)" = "Hello, Live!"
        touch "$out"
      '';
}
