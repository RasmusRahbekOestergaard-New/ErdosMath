# Erdős Problem 881: status and review of the rejected PDF

*12 December 2026*

## The problem

Let A ⊂ ℕ be an asymptotic basis of order k such that, for every infinite B ⊂ A, the set A \ B is
not a basis of order k. Must some infinite B ⊂ A leave A \ B a basis of order k + 1?

## Status: already settled by others (December 2026)

| k | Answer | Source | Machine-checked? |
|---|---|---|---|
| 1 | Yes (A is cofinite; delete a sparse infinite set) | folklore | trivial |
| 2 | Yes | Lee (cited by Yan and on the formal-conjectures issue); Lean proof in github.com/AAdityaisme/open-math-problem | Lean (claimed) |
| 17 | No | Guillabert and Camelo, arXiv 2612.07791 (4 Dec 2026) | Lean, no `sorry` (PR #173921 in lefttosolve2/open-math-agents; formal-conjectures marks 881 "research solved") |
| every k ≥ 3 | No | Xiao-Hui Yan, arXiv 2612.11282 (7 Dec 2026) | paper only |

Guillabert and Camelo say their method should reach every k ≥ 13. Yan claims every k ≥ 3, which
with Lee gives the full picture. I have only read the abstracts and the GitHub discussion, not the
full papers.

The key mechanism in the Lean disproof ("ResidueTrap"): 0 ∈ A, A is a k-basis, and every
a ∈ A \ {0} has its own large *private target* t(a), injective in a, that is not a sum of k + 1
elements of A \ {a}. Then for any infinite B, the targets t(a), a ∈ B, are infinitely many integers
outside (k+1)(A \ B), so A \ B is not a (k+1)-basis; by padding with 0 it is not a k-basis either.

## Where the rejected PDF goes wrong

The PDF uses the same private-witness idea, plus a "booster" element 1, and claims a counterexample
for every k ≥ 2. (The k ≥ 2 claim already clashes with Lee's positive answer for k = 2.)

**Fatal error: the coverage blocks make the witnesses useless.** In §7 each stage s covers the
interval I_s = [T_s, T_{s+1} − 1] at order k using a digit block D_s^(3) alone (Lemma 10: every
n ∈ I_s is a sum of k elements of D_s^(3)). Three consequences:

1. **C alone is a k-basis**, so A \ {1} = C is a k-basis. The booster witnesses q_s cannot exist.
   Concretely, q_s is placed in (T_s/200k, T_s/10k), and since T_s ≥ 1000k³·T_{s−1}, q_s lies inside
   I_{s−1}, which is already in k·D_{s−1}^(3) ⊂ kC. Lemma 9's step "finitely many hyperplanes cannot
   cover a large box" fails here: the variables are confined to a fixed window, and the hyperplanes
   u_1 + … + u_{k−1} = n − 1 for n ∈ kS cover the whole window.
2. **The private witnesses p_s are not private.** p_s also lies in I_{s−1}. For any fixed c, all
   large n with n − 1 in a covered interval satisfy n = 1 + (k elements of D_r^(3)), and c belongs to
   at most one coverage block, so n ∈ (k+1)(A \ {c}) for all large n. Lemma 8's genericity step
   fails for the same reason as Lemma 9's.
3. **A is not even strongly minimal.** Delete the infinite set B = ⋃_s (D_s^(1) ∪ D_s^(2)) of witness
   elements. What is left still contains every coverage block, so A \ B is still a k-basis.

§8.2 ("no later element can occur in a sum equal to p_s") only checks *later* elements; the error is
that *earlier* coverage blocks already represent p_s and q_s.

**Second gap: Theorem 11 (finite-booster normal form).** The diagonal argument picks b_{j+1} > R_j,
but integers in [b_{j+1}, R_{j+1}) are not shown to be representable without the deleted elements,
so an infinite branch of the tree does not give a good infinite deletion. (A terminal node can still
be found when no large extension exists, by a greedy finite clean-up, but the dichotomy as written
is not proved.)

**What looks correct and reusable:**
- Proposition 7 (k = 1) is correct.
- Lemma 4 (padding) and the private-witness principle in §8.4 are correct, and are the same idea
  as the Lean disproof.
- Lemma 10 (digit-block coverage) is correct.
- Proposition 12 (no set is both a 2-basis and a minimal 3-basis, via a Sidon argument) looks
  correct on a first read and is consistent with Lee's positive k = 2 answer.

## Sources

- https://www.erdosproblems.com/881 (forum: Bloom and others flagged gaps in the May 2026 write-up)
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/881.lean
- https://github.com/google-deepmind/formal-conjectures/issues/8954
- https://research.draconitic.com/paper/77mw8m1v213x6 (Guillabert and Camelo, arXiv 2612.07791)
- https://research.draconitic.com/paper/a3saphrapn86y (Yan, arXiv 2612.11282)
- https://github.com/lefttosolve2/open-math-agents/issues/197502
- https://github.com/AAdityaisme/open-math-problem
