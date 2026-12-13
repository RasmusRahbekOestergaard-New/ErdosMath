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
| [`rudin/`](rudin) | Rudin's theorem under CH (Erdős Problem 910), from [`Problem910/`](../Problem910) | `Erdos910.Rudin.rudin_CH` (the formal-conjectures statement `erdos_910.variants.rudin_CH`) | 22 definition bundles, 128 theorems |

Each package has

* `config.json`: source project, targets and names;
* `graph.jsonl`: the declaration graph of the source project;
* `staged/`: the generated `Definitions/`, `Theorems/` and `Solutions/` files and a Lake project
  that builds them (same Lean and Mathlib as Prove2Me's default environment, v4.33.1 with Mathlib
  `0df444a`);
* `overrides.json`: hand-written titles and statements for the main theorems;
* `staged/renames.json` (when present): names changed to plain ASCII;
* `upload_manifest.json`: every API payload in upload order.

## Checks

`tools/validate.py` compares the package with the original project:

* every definition has the same type and body (`pp.all`);
* every theorem statement is identical to the original one (`pp.all`, universes included);
* every solution proves exactly its statement (`solution` and the stub have equal types), has no
  `sorry`, does not import its own target, and uses only `propext`, `Classical.choice`,
  `Quot.sound` (plus `sorryAx` from the imported statements of other theorems, which the platform
  allows and which disappears once those theorems are proved).

| Package | Definitions identical | Statements identical | Solutions check |
|---|---|---|---|
| `siegel-walfisz` | 48/48 | 160/160 | 160/160 |
| `rudin` | 219/219 | 128/128 | 128/128 |

(Definition counts include theorems that live inside definition bundles: `@[simp]` lemmas,
theorems used inside statements, and theorems used by definitions.) Here the slowest solution
compiles in about 12 s and the slowest file, a `rudin` definition bundle, in about 30 s, both
with `import Mathlib` included.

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

* Every theorem and definition has a hand-written title and statement in `overrides.json`
  (KaTeX, variables explained, the main formula in display math, and a one-line _Role_). All
  3412 formulas render without errors in KaTeX. Uploaded items cannot be edited, so read
  them once more before publishing.
* `upload.py` follows the upload playbook in
  [prove2me/prove2me_workspace](https://github.com/prove2me/prove2me_workspace)
  (`references/upload_full_project.md`): `submit-problem` and `submit-definition` answer with
  `jobs[].job_id`, which is polled at `/publish-jobs/:id`; job and submission ids are saved in
  `upload_state.json` before polling, so an interrupted run resumes without resubmitting;
  `ERROR` jobs are resubmitted, `FAILED` stops the run, and a `429` waits and retries.
* Names with primes, subscripts or Greek letters were renamed, because Prove2Me only accepts
  plain ASCII names. In `siegel-walfisz` there are three, set in `config.json`
  (`norm_sum_typeI'_le` → `norm_sum_typeI_le_aux`, `norm_sum_mul_le_abel'` →
  `norm_sum_mul_le_abel_aux`, `exists_norm_LSeries_char_le₀` → `exists_norm_LSeries_char_le_zero`).
  In `rudin` they are generated (`end₀` → `end0`, `φ_add` → `phi_add`, `foo'` → `foo_prime`, ...)
  and listed in `staged/renames.json`. The validator applies the same renames to the original
  before comparing.
* Definitions used only inside proofs (three in `rudin`, such as `Plane.rudinContinuum`) are not
  uploaded as definitions. They are copied into the solutions that use them, like the inlined
  helper lemmas.
* Most files start with `import Mathlib`, because seven source files do. Prove2Me recommends
  narrower imports to avoid timeouts. Compile times here are small, so this is probably fine.
