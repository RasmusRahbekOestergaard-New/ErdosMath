# OEIS A227244: Wu's Conjectures 1–4

`A227244.lean`, by Rasmus Rahbek Østergaard with assistance from ChatGPT, proves the four
conjectures of Chai Wah Wu on [OEIS A227244](https://oeis.org/A227244) and also gives the value on
the residue classes that Conjectures 3 and 4 leave out. Let G_k = (2^(2^k) + 1)·2^(2^(2^k)) − 1 and
let a(k) be its least prime factor (k ≥ 0).

> **Conjectures 1–4** (Wu, 10 July 2026). a(20n + 16) = 101; a(220n + 8) = 47; a(72n + 32) = 149
> when this is not covered by Conjectures 1 and 2; a(168n + 43) = 59 when n ≢ 26 (mod 55).

> **Theorem.** For every n ≥ 0, a(20n + 16) = 101 and a(220n + 8) = 47;
> a(72n + 32) = 101 if n ≡ 2 (mod 5), 47 if n ≡ 18 (mod 55), and 149 otherwise;
> a(168n + 43) = 47 if n ≡ 26 (mod 55), and 59 otherwise.

| Lean | Statement |
|---|---|
| `A227244.conjecture1` | `a (20*n+16) = 101` |
| `A227244.conjecture2` | `a (220*n+8) = 47` |
| `A227244.conjecture3` | `a (72*n+32) = 149` when 72n+32 is neither of the form 20j+16 nor 220j+8 |
| `A227244.conjecture4` | `n % 55 ≠ 26 → a (168*n+43) = 59` |
| `A227244.third_complete` | `a (72*n+32) = if n%5 = 2 then 101 else if n%55 = 18 then 47 else 149` |
| `A227244.fourth_complete` | `a (168*n+43) = if n%55 = 26 then 47 else 59` |
| `A227244.divisor_table` | for k ≥ 8 and odd 1 < d ≤ 149: the exact residue classes of k on which d divides G_k (only d = 11, 23, 47, 59, 101, 107, 139, 149 ever do) |

Conjecture 3 is formalized with "not covered by Conjectures 1 and 2" read as "the index 72n + 32
lies in neither progression 20j + 16 nor 220j + 8". `third_complete` gives the value for every n,
so the result does not depend on that reading.

**Proof.** G_k is odd. For an odd modulus d, track x = 2^(2^k) mod d and y = 2^(2^k) mod t,
where 2^t ≡ 1 (mod d); then d | G_k iff (x + 1)·2^y ≡ 1 (mod d), and both coordinates advance
by squaring. From k = 8 the pair is followed for a proposed return time L; the certificate checks
2^t mod d = 1, that both coordinates really return after L steps (so minimality of the periods
is never needed), and which steps of the period give a divisor. This is a Boolean table over every
odd d ≤ 149, evaluated by the Lean kernel with `decide +kernel`, with the soundness lemmas
(`criterion`, `cycle`, `sound`) proved in Lean. The four progressions then follow by residue
arithmetic (`omega`).

[`verify_A227244.py`](verify_A227244.py) repeats the computation independently in Python (prime
moduli, Fermat's little theorem, and a check over a common period of 180180; under a second), and
[`A227244.pdf`](A227244.pdf) is a one-page write-up of the same argument (written with ChatGPT).
Its table (11: period 4, hit 1; 23: 20, 5; 47: 110, 8 and 11; 59: 84, 21 and 43; 101: 20, 16;
107: 156, 43; 139: 110, 7; 149: 36, 32) matches the Python output and `divisor_table`, and its
theorem matches the Lean statements.

## Status

* These are not the first proofs. H. Ma and W. Zhang's preprint *Exact least prime factors and
  exceptional classes for Wu's conjectures on (2^{2^n}+1)2^{2^{2^n}}−1*
  ([Zenodo, doi:10.5281/zenodo.24410622](https://zenodo.org/records/24410622), November 2026)
  states the same exact values, including both excluded classes of Conjecture 3 and the excluded
  class of Conjecture 4, by finite modular tables. Automated Lean projects (the-omega-institute's
  `trureturing` issues and `lean4human` repositories, November–December 2026) have also worked on
  individual conjectures; we did not verify their status.
* We could not read the current OEIS entry in full, so we have not confirmed whether it marks
  Conjectures 1–4 as proved. This file is an independent, short (about 350 lines), kernel-checked
  proof of all four, with the excluded classes.

## Checking

All seven theorems use only `propext`, `Classical.choice` and `Quot.sound` (no `sorry`, no
`native_decide`). Lean v4.33.1, Mathlib `0df444a` (Prove2Me's default environment); the whole
file checks in about 10 seconds:

```sh
lake exe cache get && lake env lean A227244.lean
python3 verify_A227244.py
```

The Prove2Me package is in [`prove2me/a227244`](../../prove2me/a227244).
