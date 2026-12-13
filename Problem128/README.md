# Erdős Problem 128: sparse halves in triangle-free graphs

Erdős Problem 128 ([erdosproblems.com/128](https://www.erdosproblems.com/128)): if every set of
⌊n/2⌋ vertices of an n-vertex graph G spans more than n²/50 edges, must G contain a triangle?
Equivalently: does every triangle-free graph have a half spanning at most n²/50 edges? Balanced
blow-ups of C₅ and of the Petersen graph show that 1/50 cannot be lowered. The problem is open.

This folder has a Lean formalisation of the statement with the first reduction, a Lean proof of
the conjecture for all blow-ups of C₅ (the extremal case), and a computational search over *all*
small blow-up templates. No counterexample and no proof of the full conjecture is claimed.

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

`Erdos128/Blowup.lean` (no `sorry`; same three axioms): **the blow-up case**.

| Declaration | Content |
|---|---|
| `not_denseOnHalves_of_hom_cycleGraph` | **every graph with a homomorphism to C₅ has a half with at most n²/50 edges** |
| `not_denseOnHalves_of_colorable_two` | the same for bipartite graphs |
| `statement_of_hom_cycleGraph_case` | a counterexample admits no homomorphism to C₅ |
| `blowup_arith` | the numerical core: 50·t·a₁ ≤ n² |
| `induce_edgeSet_ncard_le_mul` | if all edges in S go between T and Y, then S spans at most \|T\|·\|Y\| edges |

`Erdos128/Slab.lean` (no `sorry`, no `native_decide`; same three axioms): **the C₅ slab
lemma** for weighted templates (see `proof/README.md` §4).

| Declaration | Content |
|---|---|
| `Slab.exists_half_le` | triangle-free `G`, induced 5-cycle `c`, weights `x` ⇒ a half `y` (`0 ≤ y ≤ x`, `∑ y = 1/2`) with `edgeW G y ≤ max 0 (1/50 − 3ε/100) + B` |
| `Slab.exists_half_le_of_offCycle_le` | **if at most 3/100 of the weight lies off the cycle, some half has edge weight ≤ 1/50** |
| `Slab.c5_lemma` | the weighted C₅ lemma: `m i + m (i+2) ≥ Q` ⇒ a half `z` with `e5 z ≤ max 0 (1/50 − 3/20·(Q − 2/5))` |
| `Slab.adj_cases` | after folding onto C₅, every edge maps to a C₅ edge or joins `U` to a vertex off the cycle |
| `Slab.exists_good_target` | the averaging step: some target `i` has `m i + m (i+2) ≥ (2 + ε)/5` |
| `Slab.pullback` | a half of the folded C₅ pulls back to a half of `G` with at most `B` extra edge weight |

`Erdos128/StrongSlab.lean` (no `sorry`, no `native_decide`; same three axioms): **the fold lemma
and the strengthened slab lemma** (see `proof/README.md` §6–§7).

| Declaration | Content |
|---|---|
| `Slab.exists_half_fold` | **fold lemma**: for any map `f : V → Fin 5` and any class pair `i, i+2` with weight ≥ `Q`, some half has `edgeW G y ≤ max 0 (1/50 − 3/20·(Q − 2/5)) + badIn G f {…} x`, where only bad edges inside the classes the half uses are counted |
| `Slab.exists_half_le_of_hom` | weighted form of the C₅ case: if `G` maps homomorphically to C₅, every weighting has a half with `edgeW ≤ 1/50` |
| `Slab.exists_half_le_strong` | **strengthened slab lemma**: triangle-free `G`, induced 5-cycle, any choice of leans `σ`, the feasibility condition (F) ⇒ a half with `edgeW ≤ 1/50 − 3ε*/100 − ε*²/50 + B̄` |
| `Slab.exists_half_avg_le` | the averaging over the ten halves together with the Jensen step |
| `Slab.lfold_count` / `Slab.sum_pairW_ge` | the counting `∑ᵢ (mᵢ(i) + mᵢ(i+2)) ≥ 2 + ε*` for the per-target folds `π_i` |

`Erdos128/Grotzsch.lean` (no `sorry`, no `native_decide`; same three axioms): **the Grötzsch
graph** (see `proof/README.md` §2–§3).

| Declaration | Content |
|---|---|
| `Slab.grotzsch_cliqueFree`, `Slab.outer_isInducedC5` | the Grötzsch graph is triangle-free and its outer cycle is an induced C₅ |
| `Slab.grotzsch_apex_zero` | **apex weight 0**: if the apex has weight 0, some half has `edgeW ≤ 1/50` |
| `Slab.grotzsch_Hstar` | the explicit half H* for D₅-symmetric weights with `c ≤ 1/6` and `2b + 3c/25 ≤ 7/50` |

`Erdos128/LemmaE.lean` (no `sorry`, no `native_decide`; same three axioms): **Lemma E and weighted
Mantel** (see `proof/README.md` §9).

| Declaration | Content |
|---|---|
| `Slab.edgeW_le_sq_div_four` | **weighted Mantel**: on a triangle-free graph, `edgeW G x ≤ (∑ x)²/4` for `x ≥ 0` |
| `Slab.exists_half_le_of_indep_bound` | if `I` is independent and `x(I) = 1/2 − t`, `t ≥ 0`, the half "all of `I` plus the fraction `t/x(R)` of the rest" has `edgeW ≤ t(1/2 − t) + t²/4` |
| `Slab.exists_half_le_of_indep` | **Lemma E**: triangle-free `G`, independent `I` with `x(I) ≥ 1/2 − 427/10000` ⇒ a half with `edgeW ≤ 1/50` |
| `Slab.grotzsch_lemmaE` | Lemma E for the Grötzsch graph: the certificate search only has to cover `P_δ` |

**Not formalised.** Two parts are computational and are checked only by the Python scripts in
`proof/`: the 93-cell exact Bernstein certificate for D₅-symmetric Grötzsch weights (§3), and the
numerical studies (§5–§7: away-region scans, adversarial tests and coverage of the strengthened
lemma).

This case is already known on paper. Bedenknecht, Mota, Reiher and Schacht
([arXiv:1609.05712](https://arxiv.org/abs/1609.05712), Thm 1.2) prove the conjecture for all graphs
homomorphic to an Andrásfai graph, and C₅ is the smallest of these. The Lean proof here is a
short self-contained argument for the C₅ case.

"Homomorphism to C₅" means a subgraph of a blow-up of C₅ with arbitrary, possibly empty, class
sizes, so this covers unbalanced blow-ups and every n, not only the balanced extremal examples.
Proof: let a₀,…,a₄ be the class sizes (indices mod 5). Rotate so that a₄ + a₁ is the largest of
the five sums a_{i−1} + a_{i+1}, and reflect so that a₁ ≤ a₄. Let s = a₁ + a₄. If s ≥ ⌊n/2⌋,
the independent set A₄ ∪ A₁ is the half. Otherwise add t = ⌊n/2⌋ − s vertices of A₂. The only
edges in the half go between those t vertices and A₁, so there are at most t·a₁. Maximality
gives a₁ ≥ a₂ ≥ n − 2s ≥ 2t and a₄ ≥ a₁, so n ≥ 4a₁ + 2t, and
(4a₁ + 2t)² − 50·t·a₁ = 2(8a₁ − t)(a₁ − 2t) ≥ 0.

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

See `search/RESULTS.md`. Numerically, no template on at most 14 vertices and no Vega graph exceeds 1/50.

## Exact results for the Grötzsch graph

See `proof/README.md`. It has a hand proof for Grötzsch blow-ups with apex weight 0, and an exact
rational certificate, with an independent checker, for **all D₅-symmetric Grötzsch blow-ups with
any apex weight**. The Grötzsch graph is 4-chromatic, so it is not covered by the Andrásfai
result above. Its general (non-symmetric) case is still open.

**General Grötzsch weights (`proof/README.md` §8).** These are proved to give f ≤ 1/50 on an
explicit region that covers all but 0.24% of the weight simplex. The region combines a new
easy lemma (Lemma E), the strengthened slab lemma and the fold lemma. Outside it, the largest
f found numerically is 0.926/50. A box-cell certificate with an exact rational verifier
(`proof/gsearch.py`, `proof/gverify.py`) works but does not scale to the whole simplex, so the
general case remains open.

**Local lemma (all triangle-free templates).** `proof/README.md` §4 shows
f_H(x) ≤ max(0, 1/50 − 3ε/100) + B for every induced C₅. In particular, no blow-up whose weight
outside some induced C₅ is at most 3/100 can be a counterexample, whatever the weights on the C₅.
