Here we work on some of the Erdős problems. Each problem has its own folder, called ProblemXXX,
and the table below says where each one stands.

[`Progress report.docx`](Progress%20report.docx) is a plain-language summary of where each problem stands (13 December 2026).

| Problem | Category | Verification | Summary |
|---|---|---|---|
| [5](Problem5) | Partial | Lean (complete) | Limit points S of (p_{n+1} − p_n)/log n, on the formal-conjectures definitions: 0 ∈ S (from bounded gaps), ∞ ∈ S (Westzynthius), and S has positive Lebesgue measure (Erdős–Ricci), via a Lean proof of Selberg's bound for prime pairs n, n + d. All known theorems, formalised; the conjecture S = [0, ∞] stays open |
| [111](Problem111) | Exposition | Lean (complete) | Human-readable proof of Plasma AI's Lean solution (answer: yes), with a Lean bridge between the two statements |
| [128](Problem128) | Partial | Lean (complete) | Statement and first reduction in Lean, the conjecture proved for blow-ups of C₅, and a search over small blow-up templates |
| [307](Problem307) | Partial | Lean (complete) | Known reductions in Lean, and a proof that a solution needs at least 60 primes |
| [488](Problem488) | False | Lean (complete) | Counterexample from smooth numbers; Lean proof of the negation |
| [524](Problem524) | Exposition | Lean (complete) | Solved by Salem–Zygmund and Letwin–Sawhney; copy of Sigurd Høystad's Lean proof (Apache 2.0) of both envelopes, with a deterministic liminf constant |
| [528](Problem528) | Partial | Lean (complete) | Lean statement; existence of the connective constant, k ≤ C_k ≤ 2k − 1 and the bridge lower bound; computer-checked 2.4522 ≤ C₂ ≤ 2.7819 |
| [617](Problem617) | Exposition | Lean (complete for r = 6; r = 8 and r = 9 with finite hypotheses) | Solved for r ≤ 9 by others; review of Sneiderman's r = 6 proof, a complete Lean proof of r = 6 using Google DeepMind's Lean proof of Brooks's theorem (Apache 2.0), and Lean proofs of r = 8 and r = 9 assuming only the computer-checked branches of Sneiderman's terminal lemmas |
| [881](Problem881) | Exposition | Lean (complete) | Solved by others (yes for k ≤ 2, no for k ≥ 3); review of a flawed attempt, and Lean proofs of the k = 1 case and the private-target reduction |
| [910](Problem910) | Exposition | Lean (complete) | Complete Lean proof of Rudin's CH theorem (a connected M ⊆ ℝ² with M \ N countable for every nondegenerate connected N ⊆ M), checked against the exact formal-conjectures statement `erdos_910.variants.rudin_CH` |
| [995](Problem995) | Exposition | Lean (complete) | Solved by Ho (answer: no); copy of Sigurd Høystad's Lean proof (Apache 2.0) of the disproof and the sharp N√(log N) growth scale |
| [1056](Problem1056) | Computation | Computer check | A060427 a(15) = 34614961, a(16) = 169916011 |
| [1182](Problem1182) | Partial | Lean (complete) | Lean: R(K₃,G) ≥ 2n − 1, Chvátal's theorem (trees are good), F(n) ≥ n − 1, the host criterion, Kₙ not good; computer-checked new upper bounds F(17) ≤ 42, F(18) ≤ 40, F(19) ≤ 48, F(20) ≤ 50 |
| [1188](Problem1188) | Exposition | Lean (complete) | Solved by Snyder (F(x) = exp(x^{1+o(1)})), though the site still lists it as open; copy of Will Blair's Lean proof (MIT), checked against the exact formal-conjectures statement, and our exact counts F(x) = 0 for x ≤ 11 and 24 for 12 ≤ x ≤ 21 |
| [Bounded gaps](BoundedGaps) | Exposition | Lean (complete) | Not an Erdős problem: p_{n+1} − p_n ≤ 246 infinitely often (Polymath 8b) and ≤ 600 (Maynard), unconditionally in Lean, by feeding our Bombieri–Vinogradov proof into AxiomMath's PrimeGapsLib (Apache 2.0), which formalises the sieve with BV as a hypothesis |
| [Bounded gaps research](BoundedGapsResearch) | Survey | Computer check | Not an Erdős problem: survey of the 2026 bounded prime gap claims (246 down to a claimed 176), Maynard's M_k and narrow admissible tuples recomputed, and ranked ideas for lowering the bound |
| [Three primes](ThreePrimes) | Exposition | Lean (complete) | Not an Erdős problem: Vinogradov's theorem that every large odd number is a sum of three primes, self-contained on top of our Siegel–Walfisz. All 5 stages are done and the theorem is proved unconditionally, using only the standard axioms. The proof covers the circle method on roots of unity, Vinogradov's minor-arc bound via Vaughan's identity, the major arcs via Ramanujan sums and Siegel–Walfisz, the singular series, and the prime number theorem with an error term via Perron's formula for −ζ'/ζ − ζ |
| [Elliott–Halberstam](ElliottHalberstam) | Statement | Lean (complete) | Not an Erdős problem: Lean statement of the open Elliott–Halberstam conjecture (π and ψ forms, level θ, Bombieri–Vinogradov), with the elementary structural lemmas proved, a proof that the bound fails when summed over all q ≤ x, the equivalence of the π, ϑ and ψ forms of the conjecture, the large sieve inequality in both its additive form and its form for primitive Dirichlet characters, and unconditional proofs of Siegel's theorem L(1, χ) ≥ c(ε) q^{−ε} for real characters, the Siegel–Walfisz theorem, the Bombieri–Vinogradov theorem (EH(θ) for every θ < 1/2) and the Barban–Davenport–Halberstam theorem |
| [Kloosterman sums](Kloosterman) | Exposition | Lean (complete) | Not an Erdős problem: Kloosterman sums K(a, b; q) defined in Lean with their elementary properties, the second and fourth moments, and Kloosterman's 1926 bound \|K(a, b; p)\| ≤ 2p^{3/4} for prime p. First stage towards Weil's bound 2√p, which every result on primes in progressions beyond level 1/2 needs and which is not proved here |
| [Holland–Leinhardt](HollandLeinhardt) | Exposition | Lean (complete) | Not an Erdős problem: Holland and Leinhardt's theorem (Wasserman–Faust Thm 14.2) on the mean, variance and covariance of subgraph counts in a random digraph under any stochastic mechanism, with the dyad and triad census corollaries and the count of 16 triad types |
| [Wasserman–Faust](WassermanFaust) | Exposition | Lean (complete) | Not an Erdős problem: more theorems from Wasserman and Faust's *Social Network Analysis*: Definitions 6.2–6.3 and Theorems 6.1–6.2 (Davis's clustering theorems), the Cartwright–Harary structure theorem for balance, Flament's triangle criterion, Freeman's degree centralization bound (the star is the unique extreme), and the dyad census moments of the Bernoulli random digraph |
| [Augmented rank](AugmentedRank) | Exposition | Lean (complete) | Not an Erdős problem: Nasernejad–Toledo's criterion (arXiv, 1 Dec 2026) that for a square-free monomial ideal, I^t = I^(t) up to ⌈r/2⌉ (r the mod-2 augmented rank) gives equality for all t, with the ⌈(n+1)/2⌉ and ⌈μ/2⌉ corollaries. The paper's cited splitting criterion is replaced by a self-contained combinatorial proof |
| [Brown–Ozawa](BrownOzawa) | Exposition | Lean (complete) | Not an Erdős problem: results from Brown and Ozawa's *C\*-Algebras and Finite-Dimensional Approximations*, starting with Stinespring's dilation theorem (Thm 1.5.3) for completely positive maps φ : A → 𝔹(H), with ‖φ‖ = ‖φ(1)‖ and minimality of the dilation, the Schwarz inequality and multiplicative domains of c.c.p. maps (Prop 1.5.7), CP maps from and into matrix algebras (Props 1.5.12 and 1.5.14), uniqueness of GNS representations (Prop 1.2.3), and approximate decompositions from quasicentral approximate units (Prop 1.2.2). Also, in [`BrownOzawaExtra`](BrownOzawaExtra) (Rasmus, with assistance from ChatGPT): Følner ⇒ positive definite approximation (Thm 2.6.8), the universal property of the maximal tensor product (Prop 3.3.7), the canonical expectation on a discrete crossed product (§4.1) and on the reduced crossed product (Prop 4.1.9), and the amenable-action conditions of Thm 5.1.7 |
| [Vosper](AdditiveCombinatorics/Vosper) | Exposition | Lean (complete) | Not an Erdős problem: an independent, machine-verified proof of Vosper's theorem (1956), by Rasmus with assistance from ChatGPT: in ℤ/pℤ, if \|A\|, \|B\| ≥ 2 and \|A + B\| = \|A\| + \|B\| − 1 ≤ p − 2, then A and B are arithmetic progressions with the same common difference. About 265 lines on Mathlib's Cauchy–Davenport, by minimal fragments (Hamidoune's method), with a two-page write-up |
| [B₃ sumset gap](AdditiveCombinatorics/B3Rigidity) | New result | Lean (complete) | Not an Erdős problem: a sharp sumset gap for B₃ sets, by Rasmus with assistance from ChatGPT. If A ⊂ ℤ is a B₃ set of n ≥ 3 integers, the two smallest values of \|A + B\| over n-element sets B are n(n+1)/2 (exactly the translates of A) and n(n+1)/2 + n − 2, attained by reflecting one element of A in another. About 240 lines on Mathlib, with a two-page write-up. No earlier statement found in the literature; priority not established |
| [B₃ translate overlap](AdditiveCombinatorics/B3Overlap) | New result | Lean (complete) | Not an Erdős problem: a follow-up to the B₃ sumset gap, by Rasmus with assistance from ChatGPT. For a B₃ set A of n integers and B of m integers with at most k points in any translate of A, \|A + B\| ≥ nm − C(m, 2) + (m − k)(k − 1), with equality attainable (k ≥ 2, m ≤ n) exactly when m ≤ 2k, and an extra m − k − 2 below that. Also classifies all B of size n ≥ 5 with the second smallest size n(n+1)/2 + n − 2: up to translation, one element of A replaced by some x = u + v − w ∉ A. About 500 lines on Mathlib, with a two-page write-up. No prior statement found in the literature; priority not established |
| [Young](Young) | Exposition | Lean (complete) | Not an Erdős problem: Young's convolution inequality ‖f ⋆ g‖_r ≤ ‖f‖_p ‖g‖_q (1/p + 1/q = 1/r + 1) on locally compact groups and in discrete form on ℤ or ZMod q, from the Carleson project's proof (Apache 2.0). For Matthew Young's hybrid large sieve (Acta Arith. 2024): the statement in Lean, the hybrid large sieve for his family of characters, his trivial bound (1.5), and the Section 2 bootstrap: Theorems 1.5 and 1.6 imply Theorem 1.1; Theorems 1.5 and 1.6 are in progress |
| [OEIS A227244](OEIS/A227244) | Exposition | Lean (complete) | Not an Erdős problem: Chai Wah Wu's Conjectures 1–4 on OEIS A227244, by Rasmus with assistance from ChatGPT: the least prime factor a(k) of (2^(2^k)+1)·2^(2^(2^k)) − 1 satisfies a(20n+16) = 101, a(220n+8) = 47, a(72n+32) = 149 (101 if n ≡ 2 mod 5, 47 if n ≡ 18 mod 55) and a(168n+43) = 59 (47 if n ≡ 26 mod 55), so the excluded classes are settled too. A kernel-checked table of every odd divisor up to 149 (`decide +kernel`, no `native_decide`), with a Python check and a one-page write-up. The same exact values were already given by H. Ma and W. Zhang (Zenodo preprint, November 2026); this is an independent proof |
| [OEIS A111869](OEIS/A111869) | Exposition | Lean (complete) | Not an Erdős problem: David A. Corneth's three conjectures on OEIS A111869, by Rasmus with assistance from ChatGPT: the least k with n² dividing C(2k,k) is (p²+1)/2 for an odd prime p, at least (p^(2r)−1)/2+1 whenever p^r divides n, and 4^r − 1 for n = 2^r, from a formula for the least k at every prime power (Kummer's theorem, as in mathlib); also a(96) = 1023. About 180 lines with a one-page write-up. Conjecture 1 was proved in Lean before, by KoaOkano (Left to Solve); we found no earlier proof of Conjectures 2 and 3 |
| [Lonely Runner](LonelyRunner/LonelyShift) | Partial | Lean (complete) | Not an Erdős problem: a conditional criterion for the open Lonely Runner conjecture (known up to 13 runners), by Rasmus with assistance from ChatGPT. If no time is lonely and q is a prime with k < q ≤ 2k dividing no speed, every signed residue class {b, −b} mod q contains a speed; at q = 2k − 1 some speed v ≡ −2M (mod q) must satisfy (k − 1)v > M, where M is the fastest speed. For 16 runners this gives a sufficient test (no speed divisible by 31, plus one exclusion), which settles only the instances it covers. An example shows the grid method alone cannot finish. About 280 lines with a two-page write-up |

## Categories

| Category | Meaning |
|---|---|
| Proven | We proved the conjecture |
| False | We disproved the conjecture |
| Partial | The problem is still open, but we have real partial results |
| Computation | A computed value or record |
| Exposition | Explaining or formalising someone else's solution |
| Statement | A precise Lean statement of an open problem, with only elementary lemmas proved |
| New result | A new theorem of our own outside the Erdős problems, with no earlier statement found |
| Survey | A research note on an open problem: literature, computations and ideas, no new theorem |

## Verification

| Tag | Meaning |
|---|---|
| Lean (complete) | Lean proof with no `sorry` |
| Lean (some `sorry`) | Lean proof with some steps still open |
| Computer check | Checked by a program, not by a proof assistant |
| Paper only | Written proof, not machine-checked |

When a problem changes status, update its row here. Folder names stay ProblemXXX, so links and
Lean project paths do not break.

## License

This repository is licensed under the [Apache License 2.0](LICENSE), the same license as Mathlib.
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Folders that name other authors keep
their own copyright notices.
