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

  readmeDocsSrc = sourceOf [
    ../README.ja.md
    ../README.md
  ];

  archSrc = sourceOf [
    ../README.ja.md
    ../README.md
    ../PHILOSOPHY.ja.md
    ../PHILOSOPHY.md
    ../CONTRIBUTING.ja.md
    ../CONTRIBUTING.md
    ../docs
    proofFiles
    ../packages
    bootstrapRowaOnly
    ../examples
    ../templates
    ../tests
  ];

  certifyRepoSrc = sourceOf [
    ../packages
    bootstrapRowaOnly
    ../examples
    ../templates
    ../tests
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
    ../packages/std
    ../examples/webapp/array_lib.rowa
    ../tests/unit/wit_demo.wit
    ../tests/compiler
  ];

  wasiSrc = sourceOf [
    ../packages/std
    ../tests/e2e/wasi_p3_cli.rowa
    ../tests/e2e/wasi_p3_concur.rowa
    ../tests/e2e/wasi_p3_sockets.rowa
    ../tests/e2e/wasi_mock_world.wit
    ../tests/e2e/wasi_mock_provider.rowa
    ../tests/e2e/wasi_mock_consumer.rowa
  ];

  conformanceSrc = sourceOf [
    ../packages/std
    ../examples/showcase.rowa
    ../tests/unit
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
