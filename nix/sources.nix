{ lib }:
let
  root = ../.;
  fs = lib.fileset;
  sourceOf =
    paths:
    fs.toSource {
      inherit root;
      fileset = fs.unions paths;
    };
  bootstrapRowaOnly = fs.fileFilter (f: f.hasExt "rowa") ../bootstrap;
  proofFiles = fs.fileFilter (
    f:
    f.hasExt "lean"
    || builtins.elem f.name [
      "lakefile.toml"
      "lean-toolchain"
      "lake-manifest.json"
    ]
  ) ../proof;
in
{
  stdOnlySrc = "${sourceOf [ ../packages/std ]}/packages/std";

  stdWitSrc = "${sourceOf [ ../packages/std/wasi/wit ]}/packages/std/wasi/wit";

  rowacPkgSrc = "${sourceOf [ ../packages/rowac ]}/packages/rowac";

  rowaPkgSrc = "${sourceOf [ ../packages/rowa ]}/packages/rowa";

  compilerSrc = sourceOf [
    ../packages/std
    ../packages/rowac
  ];

  rowaCliSrc = sourceOf [
    ../packages/std
    ../packages/rowac
    ../packages/rowa
  ];

  judgeSrc = sourceOf [
    ../packages/std
    ../bootstrap
  ];

  proofSrc = "${sourceOf [ proofFiles ]}/proof";

  verificationDocsSrc = sourceOf [
    ../docs/verification.ja.md
    ../docs/verification.md
  ];

  readmeDocsSrc = sourceOf [
    ../README.ja.md
    ../README.md
  ];

  fmtSrc = sourceOf [
    ../packages
    bootstrapRowaOnly
    ../examples
    ../templates
    ../tests
  ];

  templatesDefaultSrc = "${sourceOf [ ../templates/default ]}/templates/default";

  templatesHttpSrc = "${sourceOf [ ../templates/http-service ]}/templates/http-service";

  unitSrc = sourceOf [
    ../packages/std
    ../examples
    ../tests/unit
  ];

  compilerTestSrc = sourceOf [
    ../packages
    ../examples/webapp/array_lib.rowa
    ../tests/unit/wit_demo.wit
    ../tests/compiler
  ];

  wasiSrc = sourceOf [
    ../packages/std
    ../examples/showcase.rowa
    ../examples/webapp
    ../tests/unit
    ../tests/e2e/wasi_p3_cli.rowa
    ../tests/e2e/wasi_p3_concur.rowa
    ../tests/e2e/wasi_p3_sockets.rowa
    ../tests/e2e/wasi_mock_world.wit
    ../tests/e2e/wasi_mock_provider.rowa
    ../tests/e2e/wasi_mock_consumer.rowa
  ];

  httpSrc = sourceOf [
    ../packages/std
    ../examples/http_service
    ../tests/e2e/http_client.wit
    ../tests/e2e/wasi_p3_http.rowa
  ];

  lspSrc = sourceOf [
    ../packages/std
    ../tests/e2e/lsp_stdio.rowa
  ];
}
