# Erdős Problem 1182: literature, the 2026 claims, and what is checked here

## Published results

| Result | Source |
|---|---|
| R(K₃, G) ≥ 2n − 1 for connected G (two cliques of size n − 1 joined by a complete bipartite colouring) | [BEFRS80, p. 193] |
| every tree is good, so F(n) ≥ n − 1 | Chvátal [Ch77] |
| (17n + 1)/15 ≤ F(n) for n ≥ 4, and F(n) ≤ (27/4 + o(1)) n (log n)² | [BEFRS80, Theorem 1] |
| n^{3/2}(log n)^{1/2} ≪ f(n) ≪ n^{5/3}(log n)^{2/3} | [BEFRS80, Theorem 2] |
| F(n) ≤ 84n (random regular graphs are not good) | Brandt [Br96], preprint |
| F(n) < 50n for large n | Nikiforov–Rousseau [NiRo09, Theorem 5.1] |
| f(n) ≪ n^{3/2} log n | Sudakov [Su07] |
| F(n) and f(n) for n ≤ 12 | Brandt–Brinkmann–Harmuth [BBH98, Table 2] |

So F(n) = Θ(n) and the third question (F(n)/n → ∞?) has answer no. Brandt expects
2n < F(n) < 6n for large n. Note that F(12) = 23 < 24 [BBH98], so the lower half can only hold
for large n.

## Unrefereed claims (2026)

These are listed on the problem's forum page or on GitHub. None is refereed.

| Claim | Who | Form | Checked here? |
|---|---|---|---|
| F(n) ≥ n + ⌊(n − 1)/6⌋, F(n) ≤ 11n/2 for large n (and 5.03n), F(13) ≤ 24, F(14) ≤ 29, …, F(20) ≤ 53 | P. Kataria, [Sovi11/erdos-1182](https://github.com/Sovi11/erdos-1182) | preprint + code | **small-n certificates: yes**, see below |
| 43 F(n) ≥ 51n − 46 for n ≥ 4 (so F(n) ≳ 1.186n) | [sntntHb/erdos-1182-lower-bound](https://github.com/sntntHb/erdos-1182-lower-bound) | Lean (core, v4.36) | no |
| F(n) < 11n/2 for large n | [sntntHb/erdos-1182-upper-bound](https://github.com/sntntHb/erdos-1182-upper-bound) | Lean (Mathlib) | no |
| f(n) = Θ(n^{3/2} √log n), settling the first question | Q. Gu (forum), [Liesegang/erdos-1182-lean](https://github.com/Liesegang/erdos-1182-lean), Palomar `PALOMAR-2026-11-28-000021` | Lean | no |
| Chvátal's theorem and F(n) ≥ n − 1 | [laughingbear/erdos-1182-lean](https://github.com/laughingbear/erdos-1182-lean) | Lean | reproved independently here |

formal-conjectures (`FormalConjectures/ErdosProblems/1182.lean`) marks the f-part, the F-part
(as `F = Θ(n)`) and the third question as solved, citing the Palomar Lean entry; the site still
lists the problem as open, presumably because the f-part rests on an unrefereed proof. The precise
constants for F (Brandt's 2n < F(n) < 6n, lower half) remain open.

We did not rebuild the three large Lean developments above. Rebuilding them and proving a Lean
bridge from their definitions to the formal-conjectures `F` (as was done for Problem 111) would be
the natural next step; the lower-bound one states its result for its own `PropGraph`/`F`, which
look equivalent to ours but this is not checked.

## Small n: certificates

A connected graph G on n vertices that does not embed in the complement of a triangle-free graph
H on 2n − 1 vertices is not good, so F(n) ≤ e(G) − 1. All known small-n upper bounds use blow-ups
of C₅ as H.

`computation/verify.py` checks each certificate with an encoding written directly on the 2n − 1
host vertices and a different SAT solver from the one used to find them. It confirms Kataria's
certificates for n = 13, …, 20 (his part sizes are listed in pentagram order: part i is adjacent to
parts i ± 2). `computation/RESULTS.md` has the table, including new certificates found here that improve
the claimed bounds to F(17) ≤ 42, F(18) ≤ 40, F(19) ≤ 48, F(20) ≤ 50, and give the first
explicit bounds for n = 21, …, 24.

## References

- [BBH98] S. Brandt, G. Brinkmann, T. Harmuth, *All Ramsey numbers r(K₃, G) for connected graphs
  of order 9*, Electron. J. Combin. 5 (1998), R7.
- [BEFRS80] S. A. Burr, P. Erdős, R. J. Faudree, C. C. Rousseau, R. H. Schelp, *An extremal
  problem in generalized Ramsey theory*, Ars Combin. 10 (1980), 193–203.
- [Br96] S. Brandt, *Expanding graphs and Ramsey numbers*, FU Berlin preprint A 96-24 (1996).
- [Ch77] V. Chvátal, *Tree-complete graph Ramsey numbers*, J. Graph Theory 1 (1977), 93.
- [NiRo09] V. Nikiforov, C. C. Rousseau, *Ramsey goodness and beyond*, Combinatorica 29 (2009),
  227–262.
- [Su07] B. Sudakov, *Ramsey numbers and the size of graphs*, SIAM J. Discrete Math. 21 (2007),
  980–986.
