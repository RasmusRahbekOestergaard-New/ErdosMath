# Erdős Problem 1056: the k = 15 witness

A Lean proof, checked by the kernel with the standard axioms only, that p = 34614961 is prime and
that the 15 consecutive intervals [b_i, b_{i+1}) with

    b = 45567, 291445, 1119645, 3439000, 3614661, 4448850, 5767104, 11242337,
        11684542, 12800792, 18784811, 19897412, 19969552, 23762669, 33505795, 34394462

each have product ≡ 1 (mod p). This is `erdos_1056` of Formal Conjectures for k = 15. The same
computation gives 16 factorials m! ≡ 33919633 (mod p) (the Noll–Simmons form, k = 16). The search
behind the numbers is in [`Problem1056/`](../../Problem1056). Lean cannot certify that p is the
*least* such prime (OEIS A060427 a(15)); that rests on the exhaustive search.

Unlike the other packages, this one is not cut out of a larger project. It is written directly:

* `staged/Definitions/Def_Erdos1056.lean`: `AllModProdEqualsOne` (copied from Formal
  Conjectures) and `prodTree`, a product mod p that halves the range down to blocks of 64 factors
  and multiplies each block out as one big number, so that the kernel checks about 40,000 factors
  a second.
* `staged/Solutions/Sol_Erdos1056_prodTree_Ico.lean`: `prodTree` computes the product over an
  interval.
* `gen_chunks.py` cuts [1, 34394462) into 43 pieces of at most 2^20 numbers, never crossing a
  boundary, and computes each piece's residue (`chunks.json`). `gen.py` writes every other stub
  and solution and `upload_manifest.json`. Each `chunk_NN` is proved by `decide +kernel` (up to
  about 25 s). The interval, factorial and existence theorems put the pieces together with
  `Finset.prod_Ico_consecutive`.

```sh
python3 gen_chunks.py && python3 gen.py
../tools/setup_staged.sh . && (cd staged && lake build)
```
