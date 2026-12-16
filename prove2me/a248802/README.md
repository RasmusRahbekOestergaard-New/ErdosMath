# OEIS A248802: Wu's Conjecture 7

Rasmus Rahbek Østergaard's Lean proof (written with assistance from ChatGPT)
[`OEIS/A248802`](../../OEIS/A248802), cut into Prove2Me items by hand. No definitions are needed:
both statements are written out with `Nat.minFac`.

* `staged/Theorems/Thm_WuSeven_exact_minFac.lean`: a(300n+68) = 1399 if n ≡ 19 (mod 29), else 2251.
* `staged/Theorems/Thm_WuSeven_conjecture_seven.lean`: Conjecture 7 as stated on OEIS.
* `staged/Solutions/Sol_WuSeven_exact_minFac.lean`: the source file, with its namespace renamed to `WuSevenCert` (a first submission that also declared `WuSeven.exact_minFac` inside the solution was rejected by the checker) and without its
  `#print axioms` lines), followed by `theorem solution`; the kernel `decide` certificate is in it.
* `staged/Solutions/Sol_WuSeven_conjecture_seven.lean`: imports the statement of
  `WuSeven.exact_minFac` and takes the second case.

The solutions use only `propext`, `Classical.choice` and `Quot.sound`. The first one takes about
40 seconds to check locally, under the server's 300-second limit.

```sh
python3 gen_manifest.py                       # writes upload_manifest.json
(cd staged && lake build)                     # Lean v4.33.1, Mathlib 0df444a
../tools/upload.py . --live                   # needs PROVE2ME_API_KEY
```

Uploaded on 16 December 2026 (public, tag `oeis-a248802`). Both theorems show as Proved:
[`WuSeven.exact_minFac`](https://prove2.me/theorems/ad6119c1-a2c0-5cc7-8fa5-79cf3bc490d7) and
[`WuSeven.conjecture_seven`](https://prove2.me/theorems/c2acbd6d-7b87-56c0-95ab-e18a220d0e3a).
The descriptions credit the proof to Rasmus Østergaard with assistance from ChatGPT, and say that
Conjecture 7 was already proved by others.
