# Theorems from Wasserman and Faust, *Social Network Analysis*

Not an Erdős problem. Lean formalisations of results from S. Wasserman and K. Faust,
*Social Network Analysis: Methods and Applications* (Cambridge University Press, 1994), building
on the [Holland–Leinhardt](../HollandLeinhardt) folder (Theorem 14.2). As far as we could find,
none of these were in Lean or Mathlib before.

No `sorry` and no `native_decide`; every theorem uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`. Build with `lake exe cache get && lake build`
(Lean 4.33.1, the same Mathlib commit as the other folders).

## Structural balance and clusterability (Chapter 6, `Balance.lean`)

A signed graph is a graph whose lines are positive or negative; a cycle is positive when it has an
even number of negative lines.

| Book | Declaration | Content |
|---|---|---|
| balance | `SignedGraph.IsBalanced` | every cycle is positive |
| — | `isBalanced_iff_forall_closedWalk` | equivalently, every closed walk is positive (with all lines negative: König's odd-cycle theorem) |
| structure theorem | `isBalanced_iff_exists_bipartition` | **Cartwright–Harary**: balanced iff the nodes split into two subsets, positive lines inside and negative lines between |
| Definition 6.2 | `SignedDigraph.IsBalanced` | a signed digraph is balanced iff all semicycles (directions ignored) are positive |
| — | `SignedDigraph.isBalanced_iff_exists_bipartition` | the structure theorem for signed digraphs (reciprocated arcs of equal sign) |
| Definition 6.3 | `IsClusterableFin`, `IsClusterable` | clusterable: a partition into finitely many clusters, positive lines inside, negative lines between (the two forms agree on finite node sets) |
| Theorem 6.1 | `theorem_6_1`, `isClusterable_iff` | **Davis**: clusterable iff no cycle has exactly one negative line |
| Theorem 6.2 | `theorem_6_2` | **Davis**, complete signed graphs: clusterable ⇔ unique clustering ⇔ no cycle with exactly one negative line ⇔ no 3-cycle with exactly one negative line |
| p. 237 | `isBalanced_iff_triangles` | **Flament**: a complete signed graph is balanced iff all its 3-cycles are positive |
| p. 234 | `IsBalanced.isClusterable` | a balanced signed graph is clusterable (with at most two clusters) |

The key step is that, if every cycle is positive, so is every closed walk: removing the closed
detours of a walk (Mathlib's `Walk.bypass`) does not change the parity of its negative lines,
because each detour is a cycle or a step back and forth along one line.

## Degree centralization (Chapter 5, `Centralization.lean`)

Freeman's group degree centralization `C_D = Σᵢ [d(n*) − d(nᵢ)] / [(g − 1)(g − 2)]`.

| Declaration | Content |
|---|---|
| `sum_maxDegree_sub_degree_le` | Σᵢ [d(n*) − d(nᵢ)] ≤ (g − 1)(g − 2) for every graph on g nodes |
| `sum_maxDegree_sub_degree_starGraph` | the star attains the bound |
| `eq_starGraph_of_sum_eq` | for g ≥ 3, only the star attains it |
| `degreeCentralization_nonneg`, `degreeCentralization_le_one` | 0 ≤ C_D ≤ 1 |
| `degreeCentralization_eq_one_iff` | C_D = 1 exactly for the star (g ≥ 3) |

## The dyad census of a Bernoulli digraph (Chapters 13–14, `Bernoulli.lean`)

| Declaration | Content |
|---|---|
| `variance_H_of_indep`, `covariance_H_of_indep` | corollary of Theorem 14.2: if subgraphs are homogeneous and distinct ones independent, `Var(H_u) = C(g,k) q(1 − q)` and `Cov(H_u, H_v) = −C(g,k) q(u) q(v)` |
| `IsBernoulli` | arcs `i → j` independent, each present with probability `p` |
| `IsBernoulli.mean_mutual`, `variance_mutual` | `E(M) = C(g,2) p²`, `Var(M) = C(g,2) p²(1 − p²)` |
| `IsBernoulli.mean_asym`, `variance_asym` | `E(A) = C(g,2) 2p(1 − p)`, `Var(A) = C(g,2) 2p(1 − p)(1 − 2p(1 − p))` |
| `IsBernoulli.mean_null`, `variance_null` | `E(N) = C(g,2) (1 − p)²`, `Var(N) = C(g,2) (1 − p)²(1 − (1 − p)²)` |
| `IsBernoulli.covariance_mutual_asym` etc. | `Cov(M, A) = −C(g,2) p² 2p(1 − p)`, and the same pattern for (M, N) and (A, N) |

## References

J. A. Davis, Clustering and structural balance in graphs, *Human Relations* 20 (1967), 181–187.
D. Cartwright and F. Harary, Structural balance: a generalization of Heider's theory,
*Psychological Review* 63 (1956), 277–293. L. C. Freeman, Centrality in social networks:
conceptual clarification, *Social Networks* 1 (1979), 215–239. C. Flament, *Applications of Graph
Theory to Group Structure*, Prentice-Hall, 1963.
