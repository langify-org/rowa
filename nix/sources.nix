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
  ];

  certifyRepoSrc = sourceOf [
    ../packages
    bootstrapRowaOnly
    ../examples
    ../templates
  ];

  fmtSrc = sourceOf [
    ../packages
    bootstrapRowaOnly
    ../examples
    ../templates
  ];

  templatesDefaultSrc = "${sourceOf [ ../templates/default ]}/templates/default";

  templatesHttpSrc = "${sourceOf [ ../templates/http-service ]}/templates/http-service";

  conformanceSrc = sourceOf [
    ../packages/std
    ../examples/showcase.rowa
    ../examples/effect_patterns.rowa
  ];

  # Repository-relative paths of every `*.spec.rowa` observational-refinement contract under `packages/`.
  specContracts = map (p: lib.removePrefix "${toString root}/" (toString p)) (
    lib.filter (p: lib.hasSuffix ".spec.rowa" (toString p)) (lib.filesystem.listFilesRecursive ../packages)
  );

  httpSrc = sourceOf [
    ../packages/std
    ../examples/http_service
  ];
}
