# Erdős Problem 307

Erdős Problem 307 ([erdosproblems.com/307](https://www.erdosproblems.com/307)), asked by Barbeau (1976):
are there finite sets of primes P, Q with

    (Σ_{p∈P} 1/p) · (Σ_{q∈Q} 1/q) = 1 ?

The problem is still **open**. This folder has a Lean 4 + Mathlib formalisation of the known reductions,
a machine-checked proof that a solution needs **at least 60 primes**, notes on the weakened
(pairwise-coprime) version, and an independent replication of the computation showing that a
solution cannot have exactly 60 primes. `notes.md` has the mathematics.

**Prior work.** Almost all of this was found independently, but it is not new. V. Bonfioli
([github.com/ElVec1o/erdos307](https://github.com/ElVec1o/erdos307), Zenodo DOI 10.5281/zenodo.20684626)
already proves ≥ 60 in Lean, the coprime version, and **level 60 empty (≥ 61)**, computer-assisted
and formalised modulo one statement. See the top of `notes.md`. This folder is an independent
re-derivation and cross-check, documented as such.

## Results

| Statement | Where | Status |
|---|---|---|
| Structure theorem: for pairwise coprime positive P, Q, a solution forces Σ_P 1/p = ∏Q/∏P, Σ_Q 1/q = ∏P/∏Q and gcd(∏P, ∏Q) = 1 | `Erdos307/Basic.lean`, `structure_thm` | proved |
| For primes, P and Q are disjoint | `disjoint_of_primes` | proved |
| Square test: with S = P ∪ Q, M = ∏S, N = Σ_S M/s, we have N > 2M and N ± 2M = (∏Q ± ∏P)² | `square_test` | proved |
| **\|P ∪ Q\| ≥ 60** | `Erdos307/Bound.lean`, `card_ge_60`, `card_add_ge_60` | proved (one `native_decide` computation) |
| The weakened version without 1 also needs ≥ 60 elements | `scripts/weak59.py` + `notes.md` §3 | computer check (Python) |
| Parity: if \|P\| and \|Q\| are both odd then 2 ∉ P ∪ Q and \|P ∪ Q\| ≥ 1412; otherwise 2 is in one set and the other set has even size | `notes.md` §4 (from `earlier_runs/Erdos307_125_Per_Side`) | proof on paper |
| Level-60 lemmas: Jacobi kill, tail bound r ≤ num P | `Erdos307/Sixty.lean` | proved |
| No solution with exactly 60 primes (independent replication of Bonfioli) | `search/`, `scripts/*case2*`, `notes.md` §7 | **done: no solution with exactly 60 primes, so \|P ∪ Q\| ≥ 61** (computer-assisted, not formalised) |
| No solution with exactly 62 primes all ≤ 500, 63 primes all ≤ 420, or 64 primes all ≤ 400 | `search/bounded.c`, `notes.md` §8 | computer search (Legendre filter, 0 survivors) |
| **No solution with exactly 62 primes all ≤ 1,000,000** | `search/coretail.c` (≤ 10⁵), `search/ctjoin.c` (largest prime in (10⁵, 10⁶]), `notes.md` §9–10 | computer search (core/tail split, Legendre filter, 0 survivors) |

`card_ge_60` uses the axioms `propext`, `Classical.choice`, `Quot.sound` and the `native_decide`
evaluation of `check_59`, which is a depth-first search of about 3·10⁷ nodes, proved sound in Lean
(`check_sound`). `structure_thm` and `square_test` use only the three standard axioms.

**Note on "≥ 60".** The problem page derives |P ∪ Q| ≥ 60 from Σ 1/p ≥ 2. That step alone gives only
≥ 59, because the reciprocals of the first 59 primes already sum to 2.00235… (the first 58 sum to
1.99874…). The 59-element case needs the square test: none of the 49,961 sets of 59 primes with Σ 1/p > 2
passes it.

## Building

The Mathlib cache host `lakecache.blob.core.windows.net` may be blocked in sandboxed environments;
`cache.mathlib.org` serves the same files:

```
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe cache get
lake build
```

## Scripts (`scripts/`, need `sympy`)

- `check59.py`: all 49,961 sets of 59 primes with Σ 1/p > 2, and an exact square test (0 survivors).
- `modkill.py`, `structure59.py`: the same sets ruled out by quadratic residues mod small m; their structure.
- `count.py`: counts sets of k primes with Σ 1/p > 2.
- `dfs_sim.py`: Python simulation of the Lean search `check` (29,354,843 nodes, 0 survivors).
- `weak59.py`: the 59-element case of the weakened version: no composite element fits, so it reduces to the prime case.
- `reformulations.py`: checks the identities of `notes.md` on the known examples (which use 1).

- `kill_case2.py`, `ecm_case2.py` (needs `python-flint`), `roots_case2.py`, `window_prep.py` (needs `mpmath`): the level-60 Case 2 pipeline of `notes.md` §7.

Run them from inside `scripts/` (`modkill.py` and `structure59.py` load `check59.py`).

## Level-60 search (`search/`, C, `gcc -O3 -march=native`)

- `sixty.c`: Case 1 (mode 1), plus sieves of every prime r up to a bound (modes 2 and 4); `test_filter.py` checks it against Python.
- `qsieve.c`: Legendre wheel sieve of r ≤ B for the open Case 2 bases.
- `mitm.c`, `mitm2.c`: Stage A, the meet in the middle for r > B (`mitm2.c` is the fast chunked version).
- `bounded.c`: every set of k primes all ≤ X with Σ 1/p > 2, with the Legendre filter (`notes.md` §8); survivors go to `../scripts/check_bounded.py`. Results in `../data/bounded/`.
- `coretail.c`: level-k search with the primes above X0 as a tail solved by hash lookups and a pair table (`notes.md` §9); level 62 with all primes ≤ 10⁵. Results in `../data/coretail/`; cross-checked against `bounded.c` by `../scripts/validate_coretail.sh`.
- `ctjoin.c`: the same search restricted to sets whose largest prime is in (B1, B2]; long tail loops are deferred and joined in cache-blocked passes against all tail pairs (`notes.md` §10); level 62 for (10⁵, 10⁶]. Cross-checked against `coretail.c` by `../scripts/validate_ctjoin.sh`.
- `../data/`: the bases left open after each step, and the logs of the runs.

## Earlier runs

`earlier_runs/` has seven earlier packages: see `earlier_runs/README.md`.
- Exact bounded searches: every set size with every prime ≤ 359; 60 primes, all ≤ 1000; sizes 125/126, all ≤ 1613.
- A proof that |P| = |Q| = 125 is impossible.
- The unique completion of fixed cores.
- Completions with a huge missing prime, sampled.
- An incomplete nonexistence attempt.
