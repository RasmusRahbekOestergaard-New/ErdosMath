import Mathlib

/-!
# Separators and connectedness

A *separator* of a closed set `K` is a closed set `F ⊆ K` whose complement in `K`
splits into two nonempty pieces by disjoint open sets.

Main result: a subset `N ⊆ K` that is dense in `K` is preconnected if and only if
it meets every separator of `K`. CH constructions of connected sets in the style of
Rudin (and Knaster–Kuratowski, Miller) use this to make sure the set they build is
connected: they enumerate the separators and put a point into each one.
-/

open Set Topology

namespace Erdos910.Rudin

variable {E : Type*} [TopologicalSpace E]

/-- `F` is a separator of `K`: `F` is a closed subset of `K` and `K \ F` is covered by two
disjoint open sets, each of which meets `K \ F`. (This is Rudin's "separating set", see
`isSeparator_iff`.) -/
def IsSeparator (K F : Set E) : Prop :=
  IsClosed F ∧ F ⊆ K ∧ ∃ U V : Set E, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
    K \ F ⊆ U ∪ V ∧ ((K \ F) ∩ U).Nonempty ∧ ((K \ F) ∩ V).Nonempty

/-- A dense preconnected subset of `K` meets every separator of `K`. -/
theorem inter_separator_nonempty_of_isPreconnected {K N F : Set E} (hN : IsPreconnected N)
    (hNK : N ⊆ K) (hdense : K ⊆ closure N) (hF : IsSeparator K F) : (N ∩ F).Nonempty := by
  obtain ⟨-, -, U, V, hU, hV, hUV, hcov, ⟨y, ⟨hyK, -⟩, hyU⟩, ⟨z, ⟨hzK, -⟩, hzV⟩⟩ := hF
  by_contra hNF
  rw [not_nonempty_iff_eq_empty] at hNF
  have hsub : N ⊆ U ∪ V := fun x hx =>
    hcov ⟨hNK hx, fun hxF => (eq_empty_iff_forall_notMem.1 hNF) x ⟨hx, hxF⟩⟩
  have hNU : (N ∩ U).Nonempty := (mem_closure_iff.1 (hdense hyK) U hU hyU).mono fun _ h => ⟨h.2, h.1⟩
  have hNV : (N ∩ V).Nonempty := (mem_closure_iff.1 (hdense hzK) V hV hzV).mono fun _ h => ⟨h.2, h.1⟩
  obtain ⟨x, -, hxU, hxV⟩ := hN U V hU hV hsub hNU hNV
  exact hUV.le_bot ⟨hxU, hxV⟩

/-- In a completely normal space, a subset of a closed set `K` that meets every separator
of `K` is preconnected. (No density is needed in this direction.) -/
theorem isPreconnected_of_forall_separator [T5Space E] {K N : Set E} (hK : IsClosed K)
    (hNK : N ⊆ K) (h : ∀ F, IsSeparator K F → (N ∩ F).Nonempty) : IsPreconnected N := by
  intro u v hu hv hsub hNu hNv
  by_contra huv
  rw [not_nonempty_iff_eq_empty] at huv
  set A := N ∩ u
  set B := N ∩ v
  have hAv : Disjoint A v := by
    rw [disjoint_iff_inter_eq_empty, ← huv]; ext x; simp [A, and_assoc]
  have hBu : Disjoint B u := by
    rw [disjoint_iff_inter_eq_empty, ← huv]; ext x
    simp only [B, mem_inter_iff]; tauto
  -- `A` and `B` are separated sets.
  have h1 : Disjoint (closure A) B :=
    (hAv.closure_left hv).mono_right inter_subset_right
  have h2 : Disjoint A (closure B) :=
    ((hBu.closure_left hu).mono_right inter_subset_right).symm
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    (separatedNhds_iff_disjoint.2 (completely_normal h1 h2))
  have hsep : IsSeparator K (K \ (U ∪ V)) := by
    refine ⟨hK.sdiff (hU.union hV), sdiff_subset, U, V, hU, hV, hUV, ?_, ?_, ?_⟩
    · intro x hx; by_contra hx'; exact hx.2 ⟨hx.1, hx'⟩
    · obtain ⟨x, hx⟩ := hNu
      exact ⟨x, ⟨hNK hx.1, fun h => h.2 (Or.inl (hAU hx))⟩, hAU hx⟩
    · obtain ⟨x, hx⟩ := hNv
      exact ⟨x, ⟨hNK hx.1, fun h => h.2 (Or.inr (hBV hx))⟩, hBV hx⟩
  obtain ⟨x, hxN, -, hxUV⟩ := h _ hsep
  rcases hsub hxN with hxu | hxv
  · exact hxUV (Or.inl (hAU ⟨hxN, hxu⟩))
  · exact hxUV (Or.inr (hBV ⟨hxN, hxv⟩))

/-- **Separator criterion.** For a set `N` that is dense in a closed set `K` of a completely
normal space: `N` is preconnected iff it meets every separator of `K`. -/
theorem isPreconnected_iff_forall_separator [T5Space E] {K N : Set E} (hK : IsClosed K)
    (hNK : N ⊆ K) (hdense : K ⊆ closure N) :
    IsPreconnected N ↔ ∀ F, IsSeparator K F → (N ∩ F).Nonempty :=
  ⟨fun hN _ hF => inter_separator_nonempty_of_isPreconnected hN hNK hdense hF,
    isPreconnected_of_forall_separator hK hNK⟩

/-- In a completely normal space, `IsSeparator K F` is exactly Rudin's notion of a separating
set: a closed subset `F` of `K` such that `K \ F` is not connected. -/
theorem isSeparator_iff [T5Space E] {K F : Set E} :
    IsSeparator K F ↔ IsClosed F ∧ F ⊆ K ∧ ¬ IsPreconnected (K \ F) := by
  constructor
  · rintro ⟨hF, hFK, U, V, hU, hV, hUV, hcov, hu, hv⟩
    refine ⟨hF, hFK, fun hpc => ?_⟩
    obtain ⟨x, -, hxU, hxV⟩ := hpc U V hU hV hcov hu hv
    exact hUV.le_bot ⟨hxU, hxV⟩
  · rintro ⟨hF, hFK, hnpc⟩
    refine ⟨hF, hFK, ?_⟩
    simp only [IsPreconnected, not_forall] at hnpc
    obtain ⟨u, v, hu, hv, hsub, hNu, hNv, huv⟩ := hnpc
    rw [not_nonempty_iff_eq_empty] at huv
    set N := K \ F
    set A := N ∩ u
    set B := N ∩ v
    have hAv : Disjoint A v := by
      rw [disjoint_iff_inter_eq_empty, ← huv]; ext x; simp [A, and_assoc]
    have hBu : Disjoint B u := by
      rw [disjoint_iff_inter_eq_empty, ← huv]; ext x
      simp only [B, mem_inter_iff]; tauto
    have h1 : Disjoint (closure A) B :=
      (hAv.closure_left hv).mono_right inter_subset_right
    have h2 : Disjoint A (closure B) :=
      ((hBu.closure_left hu).mono_right inter_subset_right).symm
    obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
      (separatedNhds_iff_disjoint.2 (completely_normal h1 h2))
    refine ⟨U, V, hU, hV, hUV, fun x hx => ?_, ?_, ?_⟩
    · rcases hsub hx with h | h
      exacts [Or.inl (hAU ⟨hx, h⟩), Or.inr (hBV ⟨hx, h⟩)]
    · obtain ⟨x, hx⟩ := hNu; exact ⟨x, hx.1, hAU hx⟩
    · obtain ⟨x, hx⟩ := hNv; exact ⟨x, hx.1, hBV hx⟩

end Erdos910.Rudin
