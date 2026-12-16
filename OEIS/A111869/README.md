# OEIS A111869: Corneth's conjectures on central binomial coefficients

`A111869.lean`, by Rasmus Rahbek Østergaard with assistance from ChatGPT, proves the three
conjectures of David A. Corneth on [OEIS A111869](https://oeis.org/A111869), where a(n) is the
least k ≥ 1 with n² | C(2k, k). It does so through a formula for the least such k at every prime
power: write F(m) for the least k ≥ 1 with m | C(2k, k), so that a(n) = F(n²).

> **Theorem.** For a prime p and r ≥ 1, F(p^r) = (p^r + 1)/2 if p is odd, and F(2^r) = 2^r − 1.
> Hence a(p^e) = (p^(2e) + 1)/2 for odd p, a(2^r) = 4^r − 1, and a(n) ≥ a(p^r) ≥ (p^(2r) − 1)/2 + 1
> whenever p^r | n. In particular a(96) = 1023.

| Lean | Statement |
|---|---|
| `A111869.conjecture1` | `a p = (p^2-1)/2+1` for every odd prime p (Conjecture 1) |
| `A111869.conjecture2` | `p^r ∣ n → (p^(2*r)-1)/2+1 ≤ a n` for every prime p and n > 0 (Conjecture 2, the bound from the largest prime factor, for any prime power dividing n) |
| `A111869.conjecture3` | `a (2^r) = 4^r-1` for r > 0 (Conjecture 3) |
| `A111869.odd_prime_power`, `binary_power` | `firstIndex (p^r) = p^r/2+1` (p odd), `firstIndex (2^r) = 2^r-1` |
| `A111869.odd_prime_powers` | `a (p^e) = (p^(2*e)-1)/2+1` for odd primes p |
| `A111869.divisor_lower` | `p^r ∣ n → a (p^r) ≤ a n` |
| `A111869.example96` | `a 96 = 1023` |

Here `a n = firstIndex (n^2)` and `firstIndex m` is the least k > 0 with `m ∣ centralBinom k`
(`Nat.find`; `spec` and `minimal` give its two defining properties).

**Proof.** By Kummer's theorem (mathlib's `Nat.factorization_choose`) the exponent of p in C(2k, k)
is the number of i ≥ 1 with 2(k mod p^i) ≥ p^i, and all such i have p^i ≤ 2k; so p^r | C(2k, k)
forces p^r ≤ 2k. For odd p, k = (p^r + 1)/2 gives 2(k mod p^i) = p^i + 1 for every i ≤ r, so the
bound is attained. For p = 2 and k < 2^r, the r carries force the first r binary digits of k to be
1, so k ≥ 2^r − 1, and k = 2^r − 1 works (in general k = m − 1 is a witness for any m > 1).
For a(96): 2^5 | 96 gives a(96) ≥ 4^5 − 1 = 1023, and at k = 1023 both 2^10 and 3^3 divide
C(2046, 1023).

[`A111869.pdf`](A111869.pdf) is a one-page write-up of the same argument (written with ChatGPT).
Its prime-power formula, its three corollaries and its a(96) = 1023 example match the Lean
statements.

## Status

* Conjecture 1 has been proved in Lean before: KoaOkano's proof on Left to Solve
  ([`open-math-agents` PR 14572](https://github.com/lefttosolve2/open-math-agents/pull/14572),
  listed in [Theorems-My-Chat-PRoved](https://github.com/KoaOkano/Theorems-My-Chat-PRoved)); the
  PDF credits it too.
* We found no earlier proof of Conjectures 2 and 3. The prime-power formula is a direct
  consequence of Kummer's theorem, so it may well be known; we did not search the literature
  beyond OEIS-related sources.
* We could not read the current OEIS entry (the site is not reachable from our tools), so we have
  not confirmed its wording of Conjecture 2 or whether it marks any conjecture as proved. The
  wording above follows the write-up.

## Checking

All theorems use only `propext`, `Classical.choice` and `Quot.sound` (no `sorry`, no
`native_decide`). Lean v4.33.1, Mathlib `0df444a` (Prove2Me's default environment); the whole file
checks in about 3 seconds:

```sh
lake exe cache get && lake env lean A111869.lean
```

The Prove2Me package is in [`prove2me/a111869`](../../prove2me/a111869).
