# Wilson-type congruences (Aebi–Cairns)

Rasmus Rahbek Østergaard's Lean proof (written with assistance from ChatGPT) [`FactorialProducts/WilsonFactorials`](../../FactorialProducts/WilsonFactorials)
of Theorems 2, 5 and 6 of Aebi and Cairns ([arXiv:1302.3676](https://arxiv.org/abs/1302.3676)),
cut into Prove2Me items by hand (the file is short, so no declaration graph is needed).
Uploaded on 15 December 2026; every theorem shows as Proved.

* `staged/Definitions/Def_WilsonFactorials.lean`: `hyperFactorial` (H(n) = ∏ k^k).
* Six theorems, each with its solution; proofs are copied from the source file, and its private
  helper lemmas are inlined into the solutions that use them.

| Theorem | Paper | Prove2Me |
|---|---|---|
| `WilsonFactorials.composite_double` | Theorem 6 | [page](https://prove2.me/theorems/dc417dc2-6df2-5db1-a33e-6d0c7a67cab0) |
| `WilsonFactorials.exception_nine` | Theorem 6 (n = 9) | [page](https://prove2.me/theorems/2fb6de9c-af82-5c71-b409-5f908c6ca64d) |
| `WilsonFactorials.reflection` | lemma | [page](https://prove2.me/theorems/9a4a68ad-4026-55a9-aa19-1178b4b1d71c) |
| `WilsonFactorials.super_wilson` | Theorem 2 | [page](https://prove2.me/theorems/4ff8332b-e4ee-5be2-b112-81bdc78bc512) |
| `WilsonFactorials.hyper_mul_super` | lemma | [page](https://prove2.me/theorems/f54d084f-3260-548e-9c56-0461aefb4399) |
| `WilsonFactorials.hyper_wilson` | Theorem 5 | [page](https://prove2.me/theorems/93a859c3-02b9-5381-b3fe-a9ed479c640a) |

Every solution has the exact type of its statement and uses only `propext`, `Classical.choice`
and `Quot.sound` (plus `sorryAx` from the imported statements of other theorems, which the
platform allows).

```sh
python3 gen_manifest.py                       # writes upload_manifest.json
../tools/setup_staged.sh . && (cd staged && lake build)
../tools/upload.py . --live                   # needs PROVE2ME_API_KEY
```

The theorem descriptions credit the proof to Rasmus Østergaard with assistance from ChatGPT (added
by a later edit of each description). The definition's description could not be edited (the API
has no edit for definitions), so it still says only "Lean proof by Rasmus Østergaard".
