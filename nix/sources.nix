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

  proofSrc = "${sourceOf [ ../proof ]}/proof";

  fmtSrc = sourceOf [
    ../src
    ../std
    bootstrapRowaOnly
    ../examples
    ../tests
  ];

  unitSrc = sourceOf [
    ../std
    ../bootstrap/sha256.rowa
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
