# Classical theorems of complex analysis

[`ComplexAnalysis/`](../../ComplexAnalysis) (`Holomorphic.lean`, `Classical.lean`, `Further.lean`, `Rouche.lean`, `Picard.lean`, `Reflection.lean`) cut into Prove2Me items by `cut.py` (statements and
solutions are made from the source file by deleting and renaming, never by retyping). No definitions
are needed.

```sh
python3 cut.py && python3 gen_manifest.py     # writes staged/ and upload_manifest.json
(cd staged && lake build)                     # Lean v4.33.1, Mathlib 0df444a
../tools/upload.py . --live                   # needs PROVE2ME_API_KEY
```

Uploaded on 23 and 24 December 2026 in four batches (public, tag `complex-analysis`); all 28 theorems show as Proved.

| Theorem | Prove2Me |
|---|---|
| `ComplexAnalysisExtra.holomorphic_implies_everything` | [dbd39ea3](https://prove2.me/theorems/dbd39ea3-2854-5519-8756-fb3147237772) |
| `ComplexAnalysisExtra.casorati_weierstrass` | [d4ce9fc0](https://prove2.me/theorems/d4ce9fc0-44a5-5f7c-88d2-96ff1a6c0c62) |
| `ComplexAnalysisExtra.dense_range_of_ne` | [367a07db](https://prove2.me/theorems/367a07db-9d16-547d-80f3-c2b64916d302) |
| `ComplexAnalysisExtra.polynomial_eval_injective` | [36bf1f81](https://prove2.me/theorems/36bf1f81-d6b4-5200-a7d6-1f1c029f380f) |
| `ComplexAnalysisExtra.injective_entire_iff_affine` | [e49ab29c](https://prove2.me/theorems/e49ab29c-4863-568f-9f65-5c5108f8dfe6) |
| `ComplexAnalysisExtra.schwarz_pick` | [47bae42a](https://prove2.me/theorems/47bae42a-c24f-5449-8416-956cec5f656b) |
| `ComplexAnalysisExtra.eqOn_id_of_two_fixed_points` | [c176c2f6](https://prove2.me/theorems/c176c2f6-f0a9-5362-a454-70c47814d6bf) |
| `ComplexAnalysisExtra.norm_deriv_le_two_mul_re` | [951be509](https://prove2.me/theorems/951be509-b99c-56da-9fec-b75e4d4e017c) |
| `ComplexAnalysisExtra.eqOn_of_isMinOn_norm` | [fbb8e5a6](https://prove2.me/theorems/fbb8e5a6-863a-5118-855f-8d8d543adee7) |
| `ComplexAnalysisExtra.exists_mem_frontier_isMinOn_norm` | [a808cc1d](https://prove2.me/theorems/a808cc1d-c956-5b4a-8230-e2710769dd9b) |
| `ComplexAnalysisExtra.eq_of_re_mul_le` | [c168b7ef](https://prove2.me/theorems/c168b7ef-442b-593d-b9b7-241ff1bf351d) |
| `ComplexAnalysisExtra.eq_of_re_le` | [cc914ead](https://prove2.me/theorems/cc914ead-9aca-5aa8-aeee-96be1b4a9764) |
| `ComplexAnalysisExtra.exists_polynomial_of_meromorphicAt_inv` | [bac59710](https://prove2.me/theorems/bac59710-6df5-5c1d-837a-885f560f9327) |
| `ComplexAnalysisExtra.meromorphicAt_of_tendsto_cobounded` | [c744f40c](https://prove2.me/theorems/c744f40c-d12a-59c4-852f-16d251ac0dbf) |
| `ComplexAnalysisExtra.exists_polynomial_of_tendsto_cobounded` | [b4835893](https://prove2.me/theorems/b4835893-c0cf-5b65-a9c1-7dab94ca8bc5) |
| `ComplexAnalysisExtra.exists_cos_sin_of_sq_add_sq` | [53166473](https://prove2.me/theorems/53166473-8400-506e-876a-bac99a87fce9) |
| `ComplexAnalysisExtra.exists_eq_const_mul_of_norm_le` | [6df5065f](https://prove2.me/theorems/6df5065f-444b-594e-a5ed-b935377a0b10) |
| `ComplexAnalysisExtra.eq_of_tendsto_div` | [e44a4646](https://prove2.me/theorems/e44a4646-a82d-536a-9acb-c369c0344220) |
| `ComplexAnalysisExtra.eq_of_forall_ne_add_mul` | [5ee18690](https://prove2.me/theorems/5ee18690-62f5-5252-a72f-e3081d7dc262) |
| `ComplexAnalysisExtra.const_or_id_of_comp_self` | [01ef57c3](https://prove2.me/theorems/01ef57c3-d7d4-5061-9401-e53406ef3ca3) |
| `ComplexAnalysisExtra.entire_involutive` | [56979c45](https://prove2.me/theorems/56979c45-b3f6-5cf8-8f82-8f152755837a) |
| `ComplexAnalysisExtra.exists_norm_eq_one_leadingCoeff_le` | [c702c275](https://prove2.me/theorems/c702c275-bf0e-5b15-b9c8-2a366503a97a) |
| `ComplexAnalysisExtra.norm_deriv_mul_le` | [3a96e95c](https://prove2.me/theorems/3a96e95c-fa21-55bb-a48d-51711bfb2897) |
| `ComplexAnalysisExtra.little_picard` | [cfd57931](https://prove2.me/theorems/cfd57931-6196-54dc-b1e4-5128e82df049) |
| `ComplexAnalysisExtra.exp_add_exp_eq_one` | [684b060b](https://prove2.me/theorems/684b060b-0098-54e2-a953-9ec1a6caeea9) |
| `ComplexAnalysisExtra.great_picard` | [b6b4ad63](https://prove2.me/theorems/b6b4ad63-7583-5acc-959a-3adfff580551) |
| `ComplexAnalysisExtra.great_picard_frequently` | [32176196](https://prove2.me/theorems/32176196-d2c6-56ed-ae54-f3b5abade2c9) |
| `ComplexAnalysisExtra.schwarz_reflection` | [10a05140](https://prove2.me/theorems/10a05140-9ef6-52ed-b265-360737835869) |

The solution of `injective_entire_iff_affine` imports the first two items it uses
(`casorati_weierstrass`, `polynomial_eval_injective`) and carries the polynomial-growth Liouville
theorem as a helper lemma. That theorem (same statement as `GlobalTheory.entire_exists_polynomial_of_poly_bound`)
and `deriv_ne_zero_of_injOn` (`AhlforsComplexAnalysis.deriv_ne_zero_of_injOn`) were already on
Prove2Me, so they were not uploaded.

Second batch: solutions import earlier items where the proof uses them (`eq_of_re_le` imports
`eq_of_re_mul_le`; `meromorphicAt_of_tendsto_cobounded` imports `casorati_weierstrass`;
`exists_polynomial_of_tendsto_cobounded` imports both of the previous pole/polynomial items). The disc
automorphism `mob a z = (z - a) / (1 - conj a * z)` and its lemmas are copied into the two
Schwarz–Pick solutions as helpers, and the entire-logarithm lemma (on Prove2Me as
`entire_has_entire_log_of_no_zeros`) is a helper of `exists_cos_sin_of_sq_add_sq`.

Third batch: `eq_of_forall_ne_add_mul` imports `eq_of_re_mul_le` and `entire_involutive` imports
`injective_entire_iff_affine`; `norm_deriv_mul_le` carries `mob`, its lemmas and `hasDerivAt_mob` as
helpers. Rouché's theorem was already on Prove2Me as an open problem,
[`QubitFreqSensing.theorem_5_4`](https://prove2.me/theorems/6223994b-250e-4273-a23f-d13a44f2e0b6)
(the disc `|z| < r`), so instead of a second copy we submitted a proof of it, now accepted (Proved).
Its solution (`OPEN` in `cut.py` and `gen_manifest.py`) carries Rouché for any centre
(`ComplexAnalysisExtra.rouche`) as a helper and imports the argument principle
[`Complex.circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt`](https://prove2.me/theorems/ce9dc355-fa99-5c5e-af90-5119e18d13b5).
The statements of these two theorems by other authors are copied from Prove2Me into `staged/Theorems/`
so that the package builds; they are not uploaded. `tools/upload.py` takes a solution's `theorem_id`
from the manifest when given, since the server search failed for `theorem_5_4`.

Fourth batch: `little_picard` and `great_picard` import Schottky's theorem,
[`MilnorDynamics.schottky_bound`](https://prove2.me/theorems/ad33741e-481a-4525-99b8-e0a869d94af0),
proved on Prove2Me by another author (its statement and its definitions module
`Def_MilnorDynamics_NormalFamilies` are copied into `staged/` so the package builds; they are not
uploaded). `great_picard` carries the circle estimate and the punctured-disc core as helpers;
`exp_add_exp_eq_one` imports `little_picard` and `great_picard_frequently` imports `great_picard`.
`schwarz_reflection` uses only Mathlib (Morera's theorem via `isConservativeOn_and_continuousOn_iff_isDifferentiableOn`).
