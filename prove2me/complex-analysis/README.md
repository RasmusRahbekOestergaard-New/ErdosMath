# Classical theorems of complex analysis

[`ComplexAnalysis/`](../../ComplexAnalysis) cut into Prove2Me items by `cut.py` (statements and
solutions are made from the source file by deleting and renaming, never by retyping). No definitions
are needed.

```sh
python3 cut.py && python3 gen_manifest.py     # writes staged/ and upload_manifest.json
(cd staged && lake build)                     # Lean v4.33.1, Mathlib 0df444a
../tools/upload.py . --live                   # needs PROVE2ME_API_KEY
```

Uploaded on 23 December 2026 (public, tag `complex-analysis`); every theorem shows as Proved.

| Theorem | Prove2Me |
|---|---|
| `ComplexAnalysisExtra.holomorphic_implies_everything` | [dbd39ea3](https://prove2.me/theorems/dbd39ea3-2854-5519-8756-fb3147237772) |
| `ComplexAnalysisExtra.casorati_weierstrass` | [d4ce9fc0](https://prove2.me/theorems/d4ce9fc0-44a5-5f7c-88d2-96ff1a6c0c62) |
| `ComplexAnalysisExtra.dense_range_of_ne` | [367a07db](https://prove2.me/theorems/367a07db-9d16-547d-80f3-c2b64916d302) |
| `ComplexAnalysisExtra.polynomial_eval_injective` | [36bf1f81](https://prove2.me/theorems/36bf1f81-d6b4-5200-a7d6-1f1c029f380f) |
| `ComplexAnalysisExtra.injective_entire_iff_affine` | [e49ab29c](https://prove2.me/theorems/e49ab29c-4863-568f-9f65-5c5108f8dfe6) |

The solution of `injective_entire_iff_affine` imports the first two items it uses
(`casorati_weierstrass`, `polynomial_eval_injective`) and carries the polynomial-growth Liouville
theorem as a helper lemma. That theorem (same statement as `GlobalTheory.entire_exists_polynomial_of_poly_bound`)
and `deriv_ne_zero_of_injOn` (`AhlforsComplexAnalysis.deriv_ne_zero_of_injOn`) were already on
Prove2Me, so they were not uploaded.
