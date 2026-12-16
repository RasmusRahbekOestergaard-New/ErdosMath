# When is the overlap bound sharp? Translate overlap for B₃ sets

`B3Overlap.lean`, by Rasmus Rahbek Østergaard with assistance from ChatGPT, is a follow-up to
[`B3Rigidity`](../B3Rigidity). Let A ⊆ ℤ be a B₃ set of n integers (two triples from A with equal
sums agree up to permutation) and B ⊆ ℤ a set of m integers. Put
k = max_t \|B ∩ (A + t)\|, the most points of B that fit in one translate of A, and
L(m) = nm − m(m−1)/2.

> * **Overlap bound.** If k ≥ 1, then \|A + B\| ≥ L(m) + (m − k)(k − 1).
> * **Below half overlap.** If 2 ≤ k < m/2, then \|A + B\| ≥ L(m) + (m − k)(k − 1) + (m − k − 2).
> * **Exact attainability.** For 2 ≤ k ≤ m ≤ n, some B with these m and k attains the overlap
>   bound if and only if m ≤ 2k.
> * **Second smallest size.** For n ≥ 5 and m = n, \|A + B\| = n(n+1)/2 + n − 2 (the second
>   smallest value, by `B3Rigidity`) exactly when a translate of B is (A \ {b}) ∪ {x} with
>   x ∉ A and x = u + v − w for some u, v, w ∈ A with v ≠ b.

| Lean | Statement |
|---|---|
| `B3Overlap.IsB3 A` | the B₃ condition (same definition as `B3Rigidity.IsB3`) |
| `B3Overlap.MaxOverlap A B k` | k = max_t \|B ∩ (A + t)\| |
| `B3Overlap.noCollision` | if every translate of A meets B at most once, \|A + B\| = \|A\|\|B\| |
| `B3Overlap.overlap_bound` | \|A\|\|B\| + (m − k)(k − 1) ≤ \|A + B\| + C(m, 2) for k ≥ 1 |
| `B3Overlap.below_half` | the same with an extra m − k − 2 when 2 ≤ k and 2k < m |
| `B3Overlap.half_overlap` | for 2 ≤ k ≤ m ≤ n: equality is attained by some B ⟺ m ≤ 2k |
| `B3Overlap.second_size_iff` | the classification of the partners B of size n with \|A + B\| = n(n+1)/2 + n − 2 (n ≥ 5) |
| `B3Overlap.isB3_iff`, `B3Overlap.exists_maxOverlap` | the usual form of B₃; the maximum k exists |

Binomial terms are moved to the left of each inequality to avoid truncated subtraction.
The key fact is again that, for x ∉ A, the translate A + x meets the whole of A + A in at most one
point. The extremal sets B for m ≤ 2k are C ∪ (S + a − c) with C ⊆ A of size k, S ⊆ C of size
m − k and c ∈ A \ C. [`B3Overlap.pdf`](B3Overlap.pdf) is a two-page exposition (written by ChatGPT);
we checked that it matches the Lean statements and follows the same proof.

**Novelty.** In December 2026 we searched the literature (including Nathanson's 2026 papers on
sumset sizes and on Sidon sets) and found no prior statement of these results. The arguments are
elementary, so a folklore version may exist; priority has not been established.

All theorems use only `propext`, `Classical.choice` and `Quot.sound`. Lean v4.33.1, Mathlib
`0df444a` (Prove2Me's default environment):

```sh
lake exe cache get && lake build
```

The results are also on Prove2Me, as the [`b3-overlap`](../../prove2me/b3-overlap) package.
