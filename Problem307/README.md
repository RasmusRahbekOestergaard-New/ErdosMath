# Erdős Problem 307

Erdős Problem 307 ([erdosproblems.com/307](https://www.erdosproblems.com/307)), asked by Barbeau (1976):
are there finite sets of primes P, Q with

    (Σ_{p∈P} 1/p) · (Σ_{q∈Q} 1/q) = 1 ?

The problem is still **open**. This folder has a Lean 4 + Mathlib formalisation of the known reductions,
a machine-checked proof that a solution needs **at least 60 primes**, and notes on the weakened
(pairwise-coprime) version. `notes.md` has the mathematics.

## Results

| Statement | Where | Status |
|---|---|---|
| Structure theorem: for pairwise coprime positive P, Q, a solution forces Σ_P 1/p = ∏Q/∏P, Σ_Q 1/q = ∏P/∏Q and gcd(∏P, ∏Q) = 1 | `Erdos307/Basic.lean`, `structure_thm` | proved |
| For primes, P and Q are disjoint | `disjoint_of_primes` | proved |
| Square test: with S = P ∪ Q, M = ∏S, N = Σ_S M/s, we have N > 2M and N ± 2M = (∏Q ± ∏P)² | `square_test` | proved |
| **\|P ∪ Q\| ≥ 60** | `Erdos307/Bound.lean`, `card_ge_60`, `card_add_ge_60` | proved (one `native_decide` computation) |
| The weakened version without 1 also needs ≥ 60 elements | `scripts/weak59.py` + `notes.md` §3 | computer check (Python) |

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

Run them from inside `scripts/` (`modkill.py` and `structure59.py` load `check59.py`).
