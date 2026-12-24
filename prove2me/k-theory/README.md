# Elementary algebraic K-theory of fields

The Lean proofs in [`KTheory`](../../KTheory) (`K1Field.lean`, `Steinberg.lean`, `MilnorK.lean`), cut into
Prove2Me items by `gen_manifest.py`: each solution is its source file(s) with every theorem made private,
followed by `theorem solution` with the exact statement type. No new definitions: the Milnor K-theory
items import the existing Prove2Me definition
[`Def_MilnorConjecture_MilnorK`](https://prove2.me/definitions/faef929e-4040-4628-9b4b-6ce3287ccbfd)
(a verbatim copy is in `staged/Definitions/` for local builds).

```sh
python3 gen_manifest.py                       # writes staged/ and upload_manifest.json
(cd staged && lake build)                     # Lean v4.33.1, Mathlib 0df444a
../tools/upload.py . --live                   # needs PROVE2ME_API_KEY
```

Each solution uses only `propext`, `Classical.choice` and `Quot.sound`.

Uploaded on 24 December 2026 (public, tag `k-theory`); all 15 solutions accepted.

| Theorem | Title | Prove2Me |
|---|---|---|
| `KTheoryExtra.commutator_eq_ker_det` (target) | The commutator subgroup of GLₙ(F) is SLₙ(F) | [7ae229e8](https://prove2.me/theorems/7ae229e8-a221-544c-9937-75f913c8f8be) |
| `KTheoryExtra.exists_abelianization_mulEquiv_units` (target) | K₁ of a field: GLₙ(F)ᵃᵇ ≅ Fˣ via the determinant | [2baa0da7](https://prove2.me/theorems/2baa0da7-e210-5713-9e35-cf33793e8ce2) |
| `KTheoryExtra.commutator_GL_two_zmod_two_ne_ker_det` | The exception: in GL₂(𝔽₂) the commutator subgroup is not SL₂ | [c06e3bb8](https://prove2.me/theorems/c06e3bb8-e920-5487-a244-e63394d33365) |
| `KTheoryExtra.exists_not_isSquare_and_not_isSquare_one_sub` | In a finite field of odd characteristic, u and 1 − u can both be non-squares | [cf5f41af](https://prove2.me/theorems/cf5f41af-9f5b-5d3d-9a29-e7dd381eefbf) |
| `KTheoryExtra.steinberg_symbol_eq_zero_of_finite` (target) | Steinberg symbols on a finite field are trivial | [6d31d06a](https://prove2.me/theorems/6d31d06a-c3f8-5566-85d2-d84a83cd8891) |
| `KTheoryExtra.symbol_update_mul` | Milnor symbols are multiplicative in each slot | [840157b1](https://prove2.me/theorems/840157b1-4ee3-5875-8de8-7783f1549ff1) |
| `KTheoryExtra.symbol_eq_zero` | The Steinberg relation for Milnor symbols | [03a13453](https://prove2.me/theorems/03a13453-bf7c-5c95-a77b-0d92fc6e888f) |
| `KTheoryExtra.symbol_neg_right` (target) | {x, −x} = 0 in Milnor K₂ | [63e54f95](https://prove2.me/theorems/63e54f95-45e3-5e9f-9eee-97246955e79a) |
| `KTheoryExtra.symbol_antisymm` (target) | Milnor K₂ symbols are antisymmetric | [3e8dbe03](https://prove2.me/theorems/3e8dbe03-f24b-50d4-aa61-9dbb84e335c5) |
| `KTheoryExtra.symbol_self` | {x, x} = {x, −1} in Milnor K₂ | [6553b7be](https://prove2.me/theorems/6553b7be-34da-5664-842d-279fa97048d0) |
| `KTheoryExtra.two_nsmul_symbol_self` | {x, x} is 2-torsion in Milnor K₂ | [c37481a5](https://prove2.me/theorems/c37481a5-06dc-55be-8d81-20a3613cb176) |
| `KTheoryExtra.closure_range_symbol` | Symbols generate the Milnor K-groups | [83c1078b](https://prove2.me/theorems/83c1078b-dfed-5cba-9e76-bd716e778ee4) |
| `KTheoryExtra.milnorK_eq_zero_of_finite` (target) | Milnor K-theory of a finite field vanishes in degrees ≥ 2 | [5d832d15](https://prove2.me/theorems/5d832d15-3c09-5216-b059-2281b8898c92) |
| `KTheoryExtra.exists_milnorK_zero_equiv` | K₀ᴹ(F) ≅ ℤ | [c5c83b54](https://prove2.me/theorems/c5c83b54-beb2-525a-91a2-c4a6020e8f7a) |
| `KTheoryExtra.exists_milnorK_one_equiv` | K₁ᴹ(F) ≅ Fˣ | [16d5994d](https://prove2.me/theorems/16d5994d-4684-5652-9f2c-cfe068358878) |

Already on Prove2Me before this upload, so not repeated: perfectness of `SLₙ(F)`
(`QEC.Coding.HighDimensionalExpander.CartwrightSteger.specialLinearGroup_commutator_eq_top`,
`Aird2026.lem_SL_perfect`), generation of `SLₙ` by transvections
(`GlobalTheory.T.special_linear_generated_by_transvections`) and the Whitehead lemma
(`GlobalTheory.GLGen.whitehead_mem`).
