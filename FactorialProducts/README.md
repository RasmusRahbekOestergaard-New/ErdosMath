# Equal values of superfactorials and hyperfactorials mod p

Two proposed OEIS sequences (analogues of A060427 for m!):

* **Superfactorial** S(m) = prod_{k<=m} k! (A000178): a(n) = least prime p with
  n values m in 1..p-1 sharing the same S(m) mod p.
  2, 5, 7, 11, 43, 43, 43, 83, 751, 1163, 1303, 2543, 24103, 31147, 31387,
  31387, 31387, 31387, 31387, 937171. Complete below 10^7 (a(21) > 10^7).
* **Hyperfactorial** H(m) = prod_{k<=m} k^k (A002109): same definition.
  2, 3, 7, 17, 17, 79, 79, 1013, 2381, 28051, 45943, 75679, 849143, 1283179.
  Complete below 3*10^6 (a(15) > 3*10^6).

For p = 3 (mod 4), S(p-2-m) = S(m) for exactly half of all m (Wilson pairing),
which is why superfactorial records come only from primes 3 mod 4 and run larger
than for hyperfactorials. For p = 1 (mod 4) the ratio is a square root of -1.

Files: `sfhf.c` (OpenMP search: `sfhf mode lo hi report`, mode 1 super, 2 hyper),
`ref.py` (independent Python check; agrees on all primes < 3000 and every term),
`go.sh` (the runs), `data/` (all primes reaching the report threshold),
`OEIS_SUBMISSION.md` (submission drafts and instructions).

`WilsonFactorials/` is a Lean proof (Lean v4.33.1, Mathlib `0df444a`) of the Wilson-type
congruences for these factorials from Aebi and Cairns (arXiv:1302.3676): sf(p−1) ≡ (p−1)!!
and H(p−1) ≡ ±(p−1)!! (mod p), and that an odd composite n > 9 divides (n−1)!!.
