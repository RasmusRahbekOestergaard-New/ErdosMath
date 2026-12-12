# Review notes for Problem 111

## 1. Statement fidelity

**Plasma's `Challenge.lean`** (what their proof is checked against by Comparator):

- `bipartizationNumber H` is the least size of `D ⊆ H.edgeSet` with `(H.deleteEdges D).coe`
  bipartite (`Colorable 2`). For `H` with finitely many vertices this is the right notion.
- `h G n` is the `sSup` over subgraphs `H : G.Subgraph` with finite vertex set of size `n`. The
  problem says "any subgraph on `n` vertices". Taking all subgraphs instead of induced ones changes
  nothing, because deleting edges never makes bipartizing harder (Lean: `bipartizationNumber_le`).
  The set is bounded by `n*n` (Lean: `bddAbove_h_set`), so the `sSup` of `ℕ` does not collapse
  to `0`.
- `chromaticCardinal` is the least `#α` with a colouring by `α`. This is the same as
  formal-conjectures (Lean: `chromaticCardinal_eq`).
- `erdos_111` is `chromaticCardinal G = ℵ₁ → Tendsto (h G n / n) atTop atTop`. That is exactly the
  question. Plasma proves the stronger `IsEmpty (G.Coloring ℕ) → …` and the Theorem itself.

`Erdos111/Statement.lean` (used by the proof) repeats the `Challenge.lean` definitions word for word.
`Solution.lean` only forwards to `FinalAssembly.lean`. I grepped the development for `sorry`, `axiom`,
`native_decide`, `implemented_by`, `extern`, `unsafe`, `run_cmd`, `initialize` and IO: the only
hits are the three intended `sorry`s in `Challenge.lean`.

**Verdict:** the Lean statement matches the problem.

## 2. A quirk in the formal-conjectures definition (n = 0)

formal-conjectures defines `hG G n = sSup {bipartiteDistance (G.induce S) | S.ncard = n}`. Since
`Set.ncard` of an infinite set is `0`, the case `n = 0` also ranges over infinite `S`. Take `S`
infinite with `G.induce S` a triangle plus isolated vertices. Then
`bipartiteDistance (G.induce S) = 1`, so `hG G 0 ≥ 1`, while every sensible reading gives
`h_G(0) = 0`.

This is harmless for `erdos_111`, because the limit ignores finitely many `n`; in Lean,
`h_eq_hG` holds for every `n ≥ 1`. It could matter for a future variant that quantifies over all
`n` (for example `hG G n ≤ C n^{1+ε}` for *all* `n`). Note that the `=O[atTop]` variants in the file are
unaffected. This might be worth reporting upstream (a one-line fix: require `S.Finite`). I did not
prove the `n = 0` example in Lean; the argument above is the whole of it.

## 3. Mathematical check

I went through every step of Plasma's blueprint and filled in details where it is brief (see
`exposition.md`). I found no gap. Points that need care, all handled correctly:

- **Closure needs the avoidance set `D`.** Without it the `⌈kρ_i⌉` copies in the key inequality could
  not be made pairwise disjoint and disjoint from the roots.
- **The derived sign is measurable** and depends only on coordinates in `M`. This is why forcing
  keeps the marginals on `M` and why $\Lambda(\sigma_u=\sigma_y)=\nu(\sigma_u\ne s_y)$.
- **Key inequality, case split.** If a forced root takes its non-forced sign, the long star alone
  costs more than `∑ m_i |E_i|`. This needs `L` large depending on `σ`, which is handled by
  Fatou's lemma, not by uniform bounds.
- **`J` depends only on root marginals.** So Lemma S, which keeps marginals on `M ∪ X`, preserves
  every earlier instance of `J` and of $(\ast)$. That is what lets Proposition L carry a mere
  existence statement through the transfinite induction.
- **Limit stages.** A pattern over $N_\xi$ ($\xi$ limit) has finitely many roots, so it is a
  pattern over some earlier $N_{\zeta_0}$, because its new vertices lie outside $N_\xi \supseteq N_{\zeta_0}$.
- **Proposition C works for non-separable Hilbert spaces.** The class key is
  $(q_1, q_2, \text{sign})$, not the basis index, so there are countably many classes even when the
  basis is uncountable. The choice function on finite index sets makes the "same $S(x)$" case work.
- **Reduction.** The `2K` (not `K`) absorbs the floor in the packing step, and padding to exactly
  `n` vertices uses that `V` is uncountable.

## 4. What I did not do

- **I did not rebuild Plasma's Lean project.** Building it means running the downloaded project's
  build (its lakefile and Lean files), and this session's permission settings blocked that. To
  check it yourself:

  ```
  git clone https://github.com/plasma-ai/erdos-111 && cd erdos-111
  lake exe cache get && lake build Solution
  ```

  Then check axioms (`#print axioms Erdos111.erdos_111` should list only `propext`,
  `Classical.choice`, `Quot.sound`), or run Comparator with `comparator.json`. Plasma's toolchain is
  Lean `v4.35.0-rc3` with Mathlib `v4.35.0-rc3`, which differs from the one used in this folder.
- I did not line-by-line audit the Lean development against the blueprint. I read the statements,
  the assembly and the definitions, not all 3,250 lines of proofs. That is the job of the Lean kernel,
  once the build is run.
- I did not review the separate $n^{1+\varepsilon}$ result (`PALOMAR-2026-11-27-000058`).
