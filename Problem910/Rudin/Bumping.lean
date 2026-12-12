import Mathlib

/-!
# Boundary bumping

If `X` is a connected subset of a metric space, `p ∈ X`, the piece `X ∩ closedBall p r` is
compact, and `X` reaches distance `r` from `p`, then the connected component of `p` in
`X ∩ closedBall p r` reaches the sphere of radius `r`.

This is the basic tool of continuum theory. It is used to show that composants of
indecomposable continua are dense, and it drives the ZFC reductions for Erdős Problem 910(i).
-/

open Set Metric Topology

namespace Erdos910.Rudin

/-- In a compact Hausdorff space, a closed set disjoint from the connected component of `x`
is disjoint from some clopen set containing `x` (components equal quasi-components). -/
theorem exists_isClopen_disjoint_of_disjoint_connectedComponent {X : Type*}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] {x : X} {F : Set X} (hF : IsClosed F)
    (hd : Disjoint (connectedComponent x) F) : ∃ s, IsClopen s ∧ x ∈ s ∧ Disjoint s F := by
  rw [connectedComponent_eq_iInter_isClopen] at hd
  have H1 := hF.isCompact.inter_iInter_nonempty
    (fun s : { s : Set X // IsClopen s ∧ x ∈ s } => s) fun s => s.2.1.1
  rw [← not_disjoint_iff_nonempty_inter, imp_not_comm, not_forall] at H1
  obtain ⟨si, H2⟩ := H1 hd.symm
  refine ⟨⋂ U ∈ si, Subtype.val U, isClopen_biInter_finset fun s _ => s.2.1,
    mem_iInter₂.2 fun s _ => s.2.2, ?_⟩
  exact (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 H2)).symm

/-- **Boundary bumping** (general form). Let `X` be preconnected, `f` continuous, and suppose
the sublevel piece `N = X ∩ {f ≤ r}` is compact, contains `p`, and `X` has a point with
`r ≤ f q`. Then the connected component of `p` in `N` meets the level set `{f = r}`. -/
theorem exists_mem_connectedComponentIn_eq_of_continuous {E : Type*} [TopologicalSpace E]
    [T2Space E] {X : Set E} (hX : IsPreconnected X) {f : E → ℝ} (hf : Continuous f)
    {p : E} (hp : p ∈ X) {r : ℝ} (hpr : f p ≤ r) (hN : IsCompact (X ∩ {y | f y ≤ r}))
    (hfar : ∃ q ∈ X, r ≤ f q) :
    ∃ q ∈ connectedComponentIn (X ∩ {y | f y ≤ r}) p, f q = r := by
  by_contra hcon
  push Not at hcon
  set N := X ∩ {y | f y ≤ r} with hNdef
  have hpN : p ∈ N := ⟨hp, hpr⟩
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN
  let F : Set N := {y | f (y : E) = r}
  have hFc : IsClosed F := isClosed_eq (hf.comp continuous_subtype_val) continuous_const
  have hd : Disjoint (connectedComponent (⟨p, hpN⟩ : N)) F := by
    rw [Set.disjoint_left]
    intro y hy hyF
    refine hcon y ?_ hyF
    rw [connectedComponentIn_eq_image hpN]
    exact ⟨y, hy, rfl⟩
  obtain ⟨s, hs, hps, hsF⟩ := exists_isClopen_disjoint_of_disjoint_connectedComponent hFc hd
  have hAc : IsClosed ((↑) '' s : Set E) :=
    (hs.1.isCompact.image continuous_subtype_val).isClosed
  have hBc : IsClosed (((↑) '' sᶜ : Set E) ∪ {y : E | r ≤ f y}) :=
    (hs.compl.1.isCompact.image continuous_subtype_val).isClosed.union
      (isClosed_le continuous_const hf)
  obtain ⟨q, hqX, hqr⟩ := hfar
  have hcover : X ⊆ ((↑) '' s : Set E) ∪ (((↑) '' sᶜ : Set E) ∪ {y : E | r ≤ f y}) := by
    intro y hy
    by_cases h : f y ≤ r
    · let z : N := ⟨y, hy, h⟩
      by_cases hz : z ∈ s
      · exact Or.inl ⟨z, hz, rfl⟩
      · exact Or.inr (Or.inl ⟨z, hz, rfl⟩)
    · exact Or.inr (Or.inr (le_of_lt (not_le.mp h)))
  obtain ⟨y, -, hyA, hyB⟩ := isPreconnected_closed_iff.1 hX _ _ hAc hBc hcover
    ⟨p, hp, ⟨⟨p, hpN⟩, hps, rfl⟩⟩ ⟨q, hqX, Or.inr hqr⟩
  obtain ⟨z, hzs, rfl⟩ := hyA
  rcases hyB with ⟨w, hws, hwz⟩ | hyr
  · have : w = z := Subtype.ext hwz
    subst this
    exact hws hzs
  · have hle : f (z : E) ≤ r := z.2.2
    exact Set.disjoint_left.mp hsF hzs (le_antisymm hle hyr)

/-- **Boundary bumping** (ball form). -/
theorem exists_mem_connectedComponentIn_dist_eq {E : Type*} [MetricSpace E] {X : Set E}
    (hX : IsPreconnected X) {p : E} (hp : p ∈ X) {r : ℝ} (hr : 0 ≤ r)
    (hN : IsCompact (X ∩ closedBall p r)) (hfar : ∃ q ∈ X, r ≤ dist q p) :
    ∃ q ∈ connectedComponentIn (X ∩ closedBall p r) p, dist q p = r :=
  exists_mem_connectedComponentIn_eq_of_continuous hX (continuous_id.dist continuous_const)
    hp (by simpa using hr) hN hfar

end Erdos910.Rudin
