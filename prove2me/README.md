# Packages for Prove2Me

This folder holds results from this repository, cut into the form that
[Prove2Me](https://prove2.me) accepts. Nothing here has been uploaded yet.

Prove2Me stores a project as three kinds of item:

* **Definitions**: Lean files with `def`s (one bundle per source module), imported as
  `Definitions.Def_<name>`.
* **Theorems**: one statement each (`preamble` + `theorem <name> ... := by sorry`), imported as
  `Theorems.Thm_<name with dots replaced by _>`.
* **Solutions**: one file per theorem that proves it as `theorem solution`, importing the
  definitions and the statements of the other theorems it uses.

The tools follow Prove2Me's guide for uploading a full project
(<https://prove2.me/references/upload_full_project.md>): the declaration graph is read from the
compiled project, and every file is made by deleting declarations from the original sources,
never by retyping them.

## Packages

| Folder | Result | Targets | Items |
|---|---|---|---|
| [`siegel-walfisz/`](siegel-walfisz) | Siegel, Siegel–Walfisz and Bombieri–Vinogradov, from [`ElliottHalberstam/`](../ElliottHalberstam) | `siegel`, `siegelWalfisz`, `bombieriVinogradov`, `bombieriVinogradovPsi` | 23 definition bundles, 160 theorems |

Each package has

* `config.json`: source project, targets and names;
* `graph.jsonl`: the declaration graph of the source project;
* `staged/`: the generated `Definitions/`, `Theorems/` and `Solutions/` files and a Lake project
  that builds them (same Lean and Mathlib as Prove2Me's default environment, v4.33.1 with Mathlib
  `0df444a`);
* `overrides.json`: hand-written titles and statements for the main theorems;
* `upload_manifest.json`: every API payload in upload order.

## Checks

`tools/validate.py` compares the package with the original project:

* every definition has the same type and body (`pp.all`);
* every theorem statement is identical to the original one (`pp.all`, universes included);
* every solution proves exactly its statement (`solution` and the stub have equal types), has no
  `sorry`, does not import its own target, and uses only `propext`, `Classical.choice`,
  `Quot.sound` (plus `sorryAx` from the imported statements of other theorems, which the platform
  allows and which disappears once those theorems are proved).

For `siegel-walfisz`: 48/48 definitions identical, 160/160 statements identical, 160/160 solutions
check. The slowest solution compiles in about 11 s here, `import Mathlib` included.

## Reproducing

```sh
cd ElliottHalberstam && lake build                      # the source project
# 1. declaration graph (edit the three placeholders in a copy of tools/ExtractGraph.lean)
lake env lean ExtractGraph_copy.lean
# 2. generate, build, check, write the manifest
cd prove2me/siegel-walfisz
python3 ../tools/generate.py config.json
(cd staged && lake build)
python3 ../tools/validate.py config.json
python3 ../tools/metadata.py config.json
# 3. dry run of the upload (sends nothing)
python3 ../tools/upload.py .
```

The live upload is `upload.py . --live` with `PROVE2ME_API_KEY` set. It needs a Prove2Me account
and has not been run.

## Before uploading

* Most theorem descriptions (152 of 160) are drafts converted from the Lean docstrings. The
  headline theorems have hand-written statements in `overrides.json`. Read and improve the drafts
  before publishing: uploaded items cannot be edited.
* Check `upload.py` against the current `skill.md`. The request shapes come from skill.md
  v0.14.5, and the field names of the auth and job responses were not documented there.
* Three declarations were renamed because Prove2Me only accepts plain ASCII names:
  `norm_sum_typeI'_le` → `norm_sum_typeI_le_aux`, `norm_sum_mul_le_abel'` →
  `norm_sum_mul_le_abel_aux`, `exists_norm_LSeries_char_le₀` →
  `exists_norm_LSeries_char_le_zero`.
* Most files start with `import Mathlib`, because seven source files do. Prove2Me recommends
  narrower imports to avoid timeouts. Compile times here are small, so this is probably fine.
