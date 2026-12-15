# Brown–Ozawa 2.6.8, 3.3.7 and 4.1

Rasmus Rahbek Østergaard's Lean files in [`BrownOzawaExtra/`](../../BrownOzawaExtra) (written with
assistance from ChatGPT), cut into Prove2Me items with the tools in [`../tools`](../tools).
Uploaded on 15 December 2026: 3 definition bundles and 18 theorems, all Proved, tagged `brown-ozawa`.

`validate.py`: definitions 15/15 identical, statements 18/18 identical, solutions 18/18 prove
their stub with the standard axioms.

Fixes after `generate.py` (so regenerating needs them again):

* `#print axioms` lines are removed from the staged files.
* `Sol_BrownOzawa41_FourierModel_positive` no longer imports `Thm_BrownOzawa268_positive` (a false
  dependency from matching the name `positive`; removed from `plan.json` too).
* The `BrownOzawa337` stubs and solutions declare `universe u` themselves: the platform compiles
  with `autoImplicit` off, and the generator had dropped the declaration.

`make_overrides.py` writes the titles and statements; `finish_manifest.py` (run after
`metadata.py`) cites the book instead of repository links.

| Theorem | Prove2Me |
|---|---|
| `BrownOzawa268.approximate` | [page](https://prove2.me/theorems/e368c8fd-e499-596f-acf4-b7fc894aadf0) |
| `BrownOzawa268.folner_to_positive_definite` | [page](https://prove2.me/theorems/c8cccf18-1282-5965-b9c3-678510ce0c0d) |
| `BrownOzawa268.folner_to_net` | [page](https://prove2.me/theorems/6b1a4c34-8df7-5d71-9a1a-c13fd313117b) |
| `BrownOzawa268.positive` | [page](https://prove2.me/theorems/4fc2ce45-3016-5d35-b4fe-751fabfaf6e5) |
| `BrownOzawa41.involution` | [page](https://prove2.me/theorems/99e73192-f8e2-57e0-ba0a-37afa800ce87) |
| `BrownOzawa41.reverse_mul` | [page](https://prove2.me/theorems/c34f8163-67cd-5fea-81ed-ad2d0965f15c) |
| `BrownOzawa41.bimodule` | [page](https://prove2.me/theorems/5f616a0a-2318-5090-b066-e1fef747a911) |
| `BrownOzawa41.recover` | [page](https://prove2.me/theorems/f1b487b4-796c-57bf-a091-01b6cca23454) |
| `BrownOzawa41.FourierModel.bimodular` | [page](https://prove2.me/theorems/e14b596c-c96c-56e3-8432-d12102508171) |
| `BrownOzawa41.parseval` | [page](https://prove2.me/theorems/e86c3f36-0b59-5277-ac38-b1efd6ac6753) |
| `BrownOzawa41.FourierModel.faithful_iff` | [page](https://prove2.me/theorems/df680bbb-a3ba-5592-a07a-f983413f2dd1) |
| `BrownOzawa41.faithful` | [page](https://prove2.me/theorems/346dad67-e011-5b87-b9fc-14935b61cbf7) |
| `BrownOzawa41.FourierModel.norm_coeff_le` | [page](https://prove2.me/theorems/67da95e5-2418-58e6-97ad-0c53458e3a02) |
| `BrownOzawa41.FourierModel.unital` | [page](https://prove2.me/theorems/7377c27f-c42a-5806-8734-4ac5b25dcdb1) |
| `BrownOzawa41.FourierModel.positive` | [page](https://prove2.me/theorems/6267374f-fa6b-5e8a-a1de-59a9977a4eba) |
| `BrownOzawa337.commuting` | [page](https://prove2.me/theorems/394b0a54-4cd8-5eaf-b955-ebc48e90caf4) |
| `BrownOzawa337.universal` | [page](https://prove2.me/theorems/38af1ad8-2259-5d6f-b11f-aefe83cb0430) |
| `BrownOzawa337.characterization` | [page](https://prove2.me/theorems/ba2b9e3a-59bc-5eb9-b7c5-4dff14417e01) |
