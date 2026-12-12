import Rudin.Indecomposable

/-!
# An indecomposable continuum is not a countable union of composants

Every composant of `K` is a countable union of closed sets of the form
`closure (connectedComponentIn (K \ ball q r) p)` with `q` in a countable dense subset of `K`
and `r = 1/(n+1)`. Each such set is a proper subcontinuum (or empty), hence nowhere dense when
`K` is indecomposable. By the Baire category theorem, `K` is not covered by countably many
composants.

Consequence used in the CH construction: removing countably many composants from a separator
always leaves points.
-/

open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type*} [MetricSpace E] {K : Set E}

/-- The closed pieces from which composants are built. -/
def piece (K : Set E) (q : E) (r : ℝ) (p : E) : Set E :=
  closure (connectedComponentIn (K \ ball q r) p)

theorem composant_subset_iUnion_piece (q : ℕ → E) (hqd : K ⊆ closure (range q)) (p : E) :
    composant K p ⊆ ⋃ (m : ℕ) (n : ℕ), piece K (q m) (1 / ((n : ℝ) + 1)) p := by
  rintro x ⟨C, ⟨hC, hpC, hCK, hCne⟩, hxC⟩
  obtain ⟨z, hzK, hzC⟩ : ∃ z ∈ K, z ∉ C := by
    by_contra h
    push Not at h
    exact hCne (hCK.antisymm h)
  have hε : 0 < infDist z C := (hC.1.isClosed.notMem_iff_infDist_pos ⟨p, hpC⟩).1 hzC
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.1 (hqd hzK) (infDist z C / 2) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < infDist z C / 2)
  have hsub : C ⊆ K \ ball (q m) (1 / ((n : ℝ) + 1)) := by
    intro c hc
    refine ⟨hCK hc, fun hcb => ?_⟩
    rw [mem_ball, dist_comm] at hcb
    have h1 : infDist z C ≤ dist z c := infDist_le_dist_of_mem hc
    have h2 := dist_triangle z (q m) c
    linarith
  exact mem_iUnion₂.2 ⟨m, n, subset_closure
    (hC.2.isPreconnected.subset_connectedComponentIn hpC hsub hxC)⟩

/-- Pieces have empty interior relative to an indecomposable `K`. -/
theorem piece_not_open_subset (hK : IsIndecomposable K) {q : E} (hq : q ∈ K) {r : ℝ}
    (hr : 0 < r) (p : E) {U : Set E} (hU : IsOpen U) (hUK : (U ∩ K).Nonempty) :
    ¬ U ∩ K ⊆ piece K q r p := by
  by_cases hp : p ∈ K \ ball q r
  · have hcl : IsClosed (K \ ball q r) := hK.1.1.isClosed.sdiff isOpen_ball
    have hsub : piece K q r p ⊆ K \ ball q r :=
      closure_minimal (connectedComponentIn_subset _ _) hcl
    refine hK.not_open_subset
      ⟨hK.1.1.of_isClosed_subset isClosed_closure (hsub.trans sdiff_subset),
        (isConnected_connectedComponentIn_iff.2 hp).closure⟩
      (hsub.trans sdiff_subset) (fun h => ?_) hU hUK
    have := hsub (h ▸ hq)
    exact this.2 (mem_ball_self hr)
  · intro h
    rw [piece, connectedComponentIn_eq_empty hp, closure_empty] at h
    obtain ⟨x, hx⟩ := hUK
    exact h hx

/-- **A nondegenerate indecomposable continuum is not a countable union of composants.** -/
theorem not_subset_iUnion_composant (hK : IsIndecomposable K) (hnt : K.Nontrivial)
    {P : Set E} (hP : P.Countable) : ¬ K ⊆ ⋃ p ∈ P, composant K p := by
  intro hcov
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.1.1
  have : Nonempty K := hnt.nonempty.to_subtype
  have : Countable P := hP.to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq K
  set q : ℕ → E := fun m => (u m : E)
  have hqd : K ⊆ closure (range q) := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := hu.exists_dist_lt (⟨x, hx⟩ : K) hε
    exact ⟨q m, ⟨m, rfl⟩, hm⟩
  let f : P × ℕ × ℕ → Set K := fun i =>
    (↑) ⁻¹' piece K (q i.2.1) (1 / ((i.2.2 : ℝ) + 1)) i.1
  have hfc : ∀ i, IsClosed (f i) := fun i => isClosed_closure.preimage continuous_subtype_val
  have hfU : ⋃ i, f i = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨p, hpP, hyp⟩ := mem_iUnion₂.1 (hcov y.2)
    obtain ⟨m, n, hy⟩ := mem_iUnion₂.1 (composant_subset_iUnion_piece q hqd p hyp)
    exact mem_iUnion.2 ⟨(⟨p, hpP⟩, m, n), hy⟩
  obtain ⟨i, y, hy⟩ := nonempty_interior_of_iUnion_of_closed hfc hfU
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 (isOpen_interior (s := f i))
  refine piece_not_open_subset hK (u i.2.1).2 (r := 1 / ((i.2.2 : ℝ) + 1)) Nat.one_div_pos_of_nat i.1 hU
    ⟨y, by rw [← hUeq] at hy; exact hy, y.2⟩ ?_
  rintro z ⟨hzU, hzK⟩
  have : (⟨z, hzK⟩ : K) ∈ interior (f i) := by rw [← hUeq]; exact hzU
  exact (interior_subset (s := f i)) this

/-- **Avoiding countably many composants.** A separator of a nondegenerate indecomposable
continuum has a point outside any countably many given composants. -/
theorem exists_mem_separator_notMem_composant (hK : IsIndecomposable K) (hnt : K.Nontrivial)
    {F : Set E} (hF : IsSeparator K F) {P : Set E} (hP : P.Countable) :
    ∃ x ∈ F, ∀ p ∈ P, x ∉ composant K p := by
  obtain ⟨y, hyK, hy⟩ := not_subset.1 (not_subset_iUnion_composant hK hnt hP)
  obtain ⟨x, hxy, hxF⟩ := composant_inter_separator_nonempty hK.1 hnt hyK hF
  refine ⟨x, hxF, fun p hpP hxp => hy (mem_iUnion₂.2 ⟨p, hpP, ?_⟩)⟩
  rw [← hK.composant_eq_of_inter ⟨x, hxy, hxp⟩]
  exact mem_composant_self hnt hyK

end Erdos910.Rudin
