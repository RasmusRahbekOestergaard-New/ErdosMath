# A sharp sumset gap for B₃ sets

`B3Rigidity.lean`, by Rasmus Rahbek Østergaard with assistance from ChatGPT, proves a sharp gap
for sumsets with a B₃ set of integers. A finite set A ⊆ ℤ is a B₃ set if any two triples of its
elements (repetitions allowed) with the same sum agree up to permutation.

> Let A ⊆ ℤ be a B₃ set of n ≥ 3 integers. As B ranges over all sets of n integers, the two
> smallest values of |A + B| are n(n+1)/2 and n(n+1)/2 + n − 2. The first occurs exactly when B is
> a translate of A. The second is attained by replacing one element b of A by its reflection
> 2a − b in another element a.

| Lean | Statement |
|---|---|
| `B3Rigidity.IsB3 A` | the B₃ condition: x + y + z = u + v + w in A forces x ∈ {u, v, w} |
| `B3Rigidity.isB3_iff` | equivalence with the usual form (equal-sum triples are permutations) |
| `B3Rigidity.translate_size` | \|A + (A + t)\| = n(n+1)/2 |
| `B3Rigidity.rigidity` | if \|B\| = n and B is not a translate of A, then \|A + B\| ≥ n(n+1)/2 + n − 2 |
| `B3Rigidity.sharp` | some B of size n, not a translate of A, has \|A + B\| = n(n+1)/2 + n − 2 |
| `B3Rigidity.core_bound` | the refined count \|A + B\| ≥ n(n+1)/2 + r(k − 1) for k = \|B ∩ A\|, r = \|B \ A\| |

The key step: two translates of A meet in at most one point, and if x ∉ A, then A + x meets the
whole of A + A in at most one point (this is where triple sums are needed). After translating B
so that it shares k ≥ 2 points with A, counting new sums gives n(n+1)/2 + r(k − 1), and
(r − 1)(k − 2) ≥ 0 gives the gap. [`B3Rigidity.pdf`](B3Rigidity.pdf) is a two-page exposition of
the same argument (written with ChatGPT); it matches the Lean proof step by step, and its example
A = {0, 1, 4, 16, 64}, B = {−1, 0, 4, 16, 64} (sizes 15 and 18) checks out.

**Novelty.** In December 2026 we searched the literature (including Nathanson's recent papers on
sumset sizes of B_h sets) and GitHub and found no earlier statement of this gap. The lower bound
|A + B| ≥ n(n+1)/2 for Sidon sets A is standard, and the argument is elementary, so a folklore
version may exist; priority has not been established.

All five theorems use only `propext`, `Classical.choice` and `Quot.sound`. Lean v4.33.1, Mathlib
`0df444a` (Prove2Me's default environment):

```sh
lake exe cache get && lake build
```

The result is also on Prove2Me, as the [`b3-rigidity`](../../prove2me/b3-rigidity) package.

A follow-up, [`B3Overlap`](../B3Overlap), sharpens the counting by the largest translate overlap
and classifies all B attaining the second smallest size.
