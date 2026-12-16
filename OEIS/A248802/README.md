# OEIS A248802: Wu's Conjecture 7

`A248802.lean`, by Rasmus Rahbek Østergaard with assistance from ChatGPT, proves Chai Wah Wu's
Conjecture 7 on [OEIS A248802](https://oeis.org/A248802) and also gives the value on the residue
class the conjecture leaves out. Let a(k) be the least prime factor of 2^(2^k+2) + 3 (k ≥ 0).

> **Conjecture 7** (Wu, 13 July 2026). If n ≢ 19 (mod 29), then a(300n + 68) = 2251.

> **Theorem.** For every n ≥ 0, a(300n + 68) = 1399 if n ≡ 19 (mod 29), and 2251 otherwise.

| Lean | Statement |
|---|---|
| `WuSeven.exact_minFac` | `(2^(2^(300n+68)+2)+3).minFac = if n % 29 = 19 then 1399 else 2251` |
| `WuSeven.conjecture_seven` | `n % 29 ≠ 19 → (2^(2^(300n+68)+2)+3).minFac = 2251`, Conjecture 7 as stated |
| `WuSeven.divisor_table` | for 2 ≤ d ≤ 2251: d divides the term iff d = 2251, or d = 1399 and n ≡ 19 (mod 29) |

**Proof.** For each d from 2 to 2251 the residues x_k = 2^(2^k) mod d satisfy x_{k+1} = x_k² mod d,
and d divides the term exactly when 4x_k + 3 ≡ 0 (mod d). From k = 68 the orbit is followed until it
returns (the return is checked, not assumed), so divisibility at k = 68 + 300n depends only on
300n modulo the period. The table for all 2250 moduli is a Boolean certificate evaluated by the
Lean kernel with `decide +kernel`, with soundness lemmas (`scan_sound`, `reduce`, `block_sound`)
proved in Lean. 2251 always divides the term, and 1399 (period 29) divides it exactly when
n ≡ 19 (mod 29); every other d ≤ 2251 never does.

[`verify_A248802.py`](verify_A248802.py) repeats the computation independently in Python (a
fraction of a second), and [`A248802.pdf`](A248802.pdf) is a one-page write-up of the same
argument (written with ChatGPT); its table (1399: cycle start 0, period 29, hit at n = 19;
2251: period 1, hit at 0) matches the Python output and the Lean statement.

## Status

* The 1399 class does not contradict Conjecture 7: the conjecture already excludes
  n ≡ 19 (mod 29), and that is exactly the class where 1399 divides the term. The new part here is
  only the explicit value 1399 on that class, and it also follows from Wu's Conjecture 4
  (a(58m + 26) = 1399 outside Conjectures 1–3, proved by Google DeepMind's AlphaProof Nexus
  according to the OEIS entry), since 300n + 68 ≡ 26 (mod 58) there and Conjectures 1–3 do not
  apply.
* Conjecture 7 itself was already proved before this: on paper in D. Bhattacharjee's preprint
  *Proof of a Progression Law for the Least Prime Factors of Fermat-Type Numbers*
  ([preprints.org 202612.0981](https://www.preprints.org/manuscript/202612.0981/v2), December 2026),
  which also shows that Conjectures 5 and 6 fail as stated, and in Lean in the GitHub repository
  `anaxia-research/a248802-least-prime-factors`. The OEIS entry does not yet mark Conjecture 7 as
  proved. This file is an independent, short, kernel-checked proof.

## Checking

`WuSeven.divisor_table`, `WuSeven.exact_minFac` and `WuSeven.conjecture_seven` use only
`propext`, `Classical.choice` and `Quot.sound` (no `sorry`, no `native_decide`). Lean v4.33.1,
Mathlib `0df444a` (Prove2Me's default environment); the kernel `decide` takes about 45 seconds:

```sh
lake exe cache get && lake env lean A248802.lean
python3 verify_A248802.py
```

The result is also on Prove2Me, proved, as the [`a248802`](../../prove2me/a248802) package
([exact value](https://prove2.me/theorems/ad6119c1-a2c0-5cc7-8fa5-79cf3bc490d7),
[Conjecture 7](https://prove2.me/theorems/c2acbd6d-7b87-56c0-95ab-e18a220d0e3a)).
