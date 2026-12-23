# Theorems from finite group theory

The Lean proofs in [`GroupTheory`](../../GroupTheory) (Frobenius's theorem on solutions of xⁿ = 1,
Szele's theorem on cyclic numbers, groups of order pq and groups of order 2p), cut into Prove2Me items by `gen_manifest.py`. Every statement uses
Mathlib only, so there is no definition bundle.

* `staged/Theorems/`: the statements of the eight public theorems.
* `staged/Solutions/`: for each, its source file with every declaration made private, and a final
  `theorem solution` with the exact type of the statement.

Each solution uses only `propext`, `Classical.choice` and `Quot.sound`.

```sh
python3 gen_manifest.py                       # writes staged/ and upload_manifest.json
(cd staged && lake build)                     # Lean v4.33.1, Mathlib 0df444a
../tools/upload.py . --live                   # needs PROVE2ME_API_KEY
```

Upload status: uploaded on 23 December 2026; all eight solutions accepted.

| Theorem | Prove2Me |
|---|---|
| `GroupTheoryExtra.frobenius` (target) | [page](https://prove2.me/theorems/3e2636de-196e-5535-a5a4-19e56ff8b3df) |
| `GroupTheoryExtra.frobenius_gcd` | [page](https://prove2.me/theorems/c1af361c-99da-53ae-9eb9-dc61f15c88e5) |
| `GroupTheoryExtra.forall_isCyclic_iff_coprime_totient` (target) | [page](https://prove2.me/theorems/2c043567-f1e8-50cf-81fb-e2c1bd028e8a) |
| `GroupTheoryExtra.isCyclic_of_card_eq_prime_mul_prime` (target) | [page](https://prove2.me/theorems/5824565d-91b2-5fb3-a280-d631d8172149) |
| `GroupTheoryExtra.isCyclic_or_nonempty_mulEquiv_dihedralGroup` (target) | [page](https://prove2.me/theorems/d97c04c6-91c0-52c7-80dc-e48ff0aaadad) |
| `GroupTheoryExtra.isCyclic_of_coprime_totient` | [page](https://prove2.me/theorems/053d4abd-a9a6-5def-9aca-51d58b0572b4) |
| `GroupTheoryExtra.exists_not_isCyclic_of_not_coprime_totient` | [page](https://prove2.me/theorems/03360672-8053-54e1-972c-9a27d4ba1533) |
| `GroupTheoryExtra.exists_not_isCyclic_card_eq_prime_mul_prime` | [page](https://prove2.me/theorems/57c978ea-dbb4-5a56-a1fb-f18392f05a3a) |
