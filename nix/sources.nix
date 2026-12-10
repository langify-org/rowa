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
  stdOnlySrc = "${sourceOf [ ../std ]}/std";

  stdWitSrc = "${sourceOf [ ../std/wasi/wit ]}/std/wasi/wit";

  compilerSrc = sourceOf [
    ../src
    ../std
  ];

  judgeSrc = sourceOf [
    ../std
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
    ../src
    ../std
    bootstrapRowaOnly
    ../examples
    ../templates
    ../tests
  ];

  templatesDefaultSrc = "${sourceOf [ ../templates/default ]}/templates/default";

  templatesHttpSrc = "${sourceOf [ ../templates/http-service ]}/templates/http-service";

  unitSrc = sourceOf [
    ../std
    ../examples
    ../tests/unit
  ];

  compilerTestSrc = sourceOf [
    ../src
    ../std
    ../examples/webapp/array_lib.rowa
    ../tests/unit/wit_demo.wit
    ../tests/compiler
  ];

  wasiSrc = sourceOf [
    ../std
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
    ../std
    ../examples/http_service
    ../tests/e2e/http_client.wit
    ../tests/e2e/wasi_p3_http.rowa
  ];

  lspSrc = sourceOf [
    ../std
    ../tests/e2e/lsp_stdio.rowa
  ];
}
