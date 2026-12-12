# Erdős Problem 128: sparse halves in triangle-free graphs

Erdős Problem 128 ([erdosproblems.com/128](https://www.erdosproblems.com/128)): if every set of
⌊n/2⌋ vertices of an n-vertex graph G spans more than n²/50 edges, must G contain a triangle?
Equivalently: does every triangle-free graph have a half spanning at most n²/50 edges? Balanced
blow-ups of C₅ and of the Petersen graph show that 1/50 cannot be lowered. The problem is open.

This folder has a Lean formalisation of the statement with the first reduction, and a
computational search over *all* small blow-up templates. No counterexample and no proof of the
conjecture is claimed.

## Lean (`Erdos128/`)

`Erdos128/Basic.lean` (no `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`):

| Declaration | Content |
|---|---|
| `Erdos128.Statement` | the statement, copied from `erdos_128` in google-deepmind/formal-conjectures |
| `DenseOnHalves.mono` | adding edges keeps every half dense |
| `exists_maximal_cliqueFree` | every triangle-free graph on a finite vertex type lies below a maximal triangle-free one |
| `statement_of_maximal` | **it suffices to prove the conjecture for maximal triangle-free graphs** |
| `not_denseOnHalves_of_isIndepSet` | an independent set of at least ⌊n/2⌋ vertices refutes density on halves |
| `degree_lt_of_denseOnHalves` | in a triangle-free counterexample, every degree is below ⌊n/2⌋ |

Build (the default Mathlib cache host may be blocked; `cache.mathlib.org` mirrors it):

```bash
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4-master lake exe cache get
lake build
```

## Why searching templates is enough

A *template* H with weights x (x ≥ 0, Σx = 1) stands for its blow-ups: vertex v becomes an
independent class of size ≈ x_v·n, and each edge becomes a complete bipartite graph. Define

    f_H(x) = min { Σ_{uv ∈ E(H)} y_u y_v : 0 ≤ y ≤ x, Σy = 1/2 }.

1. **Exactness for every n.** A minimiser has at most one partly used class. This is the
   endpoint argument in the earlier reports: moving mass between two partial classes is affine
   minus A_uv t², which is concave. With integer class sizes the minimiser is integral. Going
   from n/2 down to ⌊n/2⌋ cannot increase the minimum, and f is 2-homogeneous. So if
   max_x f_H(x) ≤ 1/50, then **every** blow-up of H on any number of vertices has a half with
   at most n²/50 edges. This includes unequal and zero class sizes, i.e. every graph
   homomorphic to H.
2. **Maximal templates suffice.** If H ⊆ H′ on the same vertices, then f_H ≤ f_H′ (this is the
   Lean lemma above, in continuous form).
3. **Twin-free templates suffice.** Every graph is a blow-up of its quotient by twin classes,
   and merging twins does not change f.

So "the conjecture holds for all graphs whose twin quotient has at most k vertices" is
equivalent to **max f_H ≤ 1/50 for every twin-free maximal triangle-free (TF-MTF) graph H on at
most k vertices**. There are few of them:

| k | 2 | 5 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---|---|---|---|---|---|---|---|---|
| TF-MTF graphs | 1 (K₂) | 1 (C₅) | 1 | 1 | 2 | 4 | 8 | 24 | 91 |

(None exist on 3, 4, 6 or 7 vertices. They were produced by `nauty-geng -tc k | search/mtf_filter`
and are listed in `search/templates/`.) For example, the census in
[cormundus/erdos-128-census](https://github.com/cormundus/erdos-128-census) covered all 88
connected triangle-free graphs on ≤ 7 vertices. Under this reduction every one of them collapses
to C₅ or K₂. The Grötzsch graph and the Vega graphs Vega2_1 and Vega2_0, from the earlier Vega
experiment, are three of the TF-MTF graphs on 11, 12 and 13 vertices. Vega3_0 to Vega3_3, on
14–16 vertices, are also TF-MTF.

Every TF-MTF graph with at least 5 vertices contains an induced C₅. It is non-bipartite, and
diameter 2 forces a shortest odd cycle of length 5. So max f_H ≥ 1/50 always, and the real
question is whether any template goes **strictly above** 1/50.

## Search results

See `search/RESULTS.md`.
