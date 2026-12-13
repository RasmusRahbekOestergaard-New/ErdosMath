# Erdős Problem 1182: Ramsey-good sparse graphs

Erdős Problem 1182 ([erdosproblems.com/1182](https://www.erdosproblems.com/1182)), a problem of
Burr, Erdős, Faudree, Rousseau and Schelp [BEFRS80]. A connected graph G on n vertices always has
R(K₃, G) ≥ 2n − 1; call G *good* if equality holds. Let f(n) be the largest number of edges of a
good connected graph on n vertices, and F(n) the largest q such that every connected graph on n
vertices with at most q edges is good. Estimate f(n) and F(n). Is F(n)/n → ∞?

**Status (December 2026).** The site lists the problem as open. The last question is answered
(no): Brandt [Br96] proved F(n) ≤ 84n and Nikiforov–Rousseau [NiRo09] F(n) < 50n, so F(n) = Θ(n).
What is open is the constant: Brandt expects 2n < F(n) < 6n for large n. `note.md` lists the
published bounds and the unrefereed claims of 2026, several of them with Lean proofs, and says
which ones this folder checks.

## What is proved in Lean (`Erdos1182/`)

No `sorry`, no `native_decide`; every theorem depends only on `propext`, `Classical.choice` and
`Quot.sound` (`lake env lean Erdos1182/Axioms.lean`). The definitions `graphRamsey`,
`IsTriangleGood`, `f` and `F` are copied from google-deepmind/formal-conjectures
(`FormalConjectures/ErdosProblems/1182.lean`, Apache 2.0), so the theorems are about the same
objects as `erdos_1182`.

| Declaration | Statement | formal-conjectures name |
|---|---|---|
| `greedy_isContained` | greedy embedding: if every vertex of G has at most b neighbours of smaller rank and every vertex of H has at most d non-neighbours, then \|V(G)\| + bd ≤ \|V(H)\| implies G ⊆ H | |
| `sq_mem_ramseySet` | R(K₃, G) ≤ n² for every G on n vertices (so the Ramsey number is finite) | |
| `ramsey_ge` | R(K₃, G) ≥ 2n − 1 for every connected G on n vertices | `erdos_1182.variants.ramsey_ge` |
| `chvatal` | **Chvátal's theorem**: every tree is good | `erdos_1182.variants.chvatal` |
| `F_ge_pred` | F(n) ≥ n − 1 for n ≥ 2 | `erdos_1182.variants.F_ge_pred` |
| `not_good_of_host` | if G does not embed in the complement of some triangle-free graph on 2n − 1 vertices, G is not good | |
| `F_lt_of_not_good` | a connected graph that is not good has more than F(n) edges | |
| `complete_not_good` | Kₙ is not good for n ≥ 3 (host: the odd cycle C₂ₙ₋₁) | |
| `F_lt_choose` | F(n) < n(n − 1)/2 for n ≥ 3 | |
| `le_F` | the API lemma of formal-conjectures | `Erdos1182.le_F` |

The proof of Chvátal's theorem: in a triangle-free colouring of K₂ₙ₋₁, either some vertex has n
neighbours in the first colour (they form a clique of the second colour, which contains every
graph on n vertices), or every vertex has at most n − 1 of them, and then the second colour has
minimum degree at least n − 1 and the tree embeds greedily in order of distance from a root.
The same greedy lemma with b = n − 1 gives the finiteness bound n².

## Computation (`computation/`)

`not_good_of_host` is the only known way to show that a graph is not good. `computation/search.py`
looks for sparse connected graphs that do not embed in the complement of a blow-up of a small
triangle-free core (C₅, the Andrásfai graphs, C₁₃(1,5), Petersen, Clebsch, Grötzsch). Each such
graph with e edges gives F(n) ≤ e − 1. It finds graphs that improve the previously claimed
bounds (Kataria 2026, unrefereed) at four values of n:

| n | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 |
|---|---|---|---|---|---|---|---|---|
| F(n) ≤ (this folder) | **42** | **40** | **48** | **50** | 56 | 59 | 58 | 65 |
| previous claim | 43 | 44 | 54 | 53 | none | none | none | none |

Every certificate is rechecked by an exhaustive backtracking search with no SAT solver
(`check_dfs.py`). These are computer checks, not Lean proofs. Details, and a recheck of all of
Kataria's certificates for n = 13, …, 20, are in `computation/RESULTS.md`.

## Build

Same toolchain and Mathlib commit as the other folders (Lean `v4.33.1`, Mathlib `0df444a`):

```
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe cache get
lake build
lake env lean Erdos1182/Axioms.lean
```

## Files

| File | Contents |
|---|---|
| `Erdos1182/Greedy.lean` | the greedy embedding lemma |
| `Erdos1182/Basic.lean` | definitions, the lower bound 2n − 1, Chvátal's theorem, F(n) ≥ n − 1, the host criterion, Kₙ |
| `Erdos1182/Axioms.lean` | `#print axioms` for the main theorems (not in the default build) |
| `note.md` | literature, the 2026 claims, and what is and is not checked here |
| `computation/` | the search for sparse graphs that are not good, the certificates, two independent checkers |
