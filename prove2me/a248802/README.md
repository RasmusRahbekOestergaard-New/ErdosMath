# OEIS A248802: Wu's Conjecture 7

Rasmus Rahbek Østergaard's Lean proof (written with assistance from ChatGPT)
[`OEIS/A248802`](../../OEIS/A248802), cut into Prove2Me items by hand. No definitions are needed:
both statements are written out with `Nat.minFac`.

* `staged/Theorems/Thm_WuSeven_exact_minFac.lean`: a(300n+68) = 1399 if n ≡ 19 (mod 29), else 2251.
* `staged/Theorems/Thm_WuSeven_conjecture_seven.lean`: Conjecture 7 as stated on OEIS.
* `staged/Solutions/Sol_WuSeven_exact_minFac.lean`: the source file unchanged (without its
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
