import Rudin.Continuum.Product

/-!
# Basic facts about sections and `G(S)`

* Strips: `IsStrip` is reflexive and transitive.
* `closure U \ U` is the union of the two ends of `U`.
* If `U ∈ G(S)`, then `S` meets `U`, and `S ∩ closure U = S ∩ U`. The first fact uses the product
  structure of `Product.lean`: if `S` missed `U`, the splitting `U = A ∪ B` would split the set of
  heights `H` into two relatively clopen parts, and the end in `closure A` forces the whole of
  `H` into the `A` part.
-/

open Set Metric Topology

namespace Erdos910.Rudin

namespace RudinSeq.Section

variable {E : Type} [MetricSpace E] {Q : RudinSeq E}

theorem IsStrip.refl (U : Section Q) : U.IsStrip U := ⟨subset_rfl, subset_rfl⟩

theorem IsStrip.trans {U V W : Section Q} (hWV : W.IsStrip V) (hVU : V.IsStrip U) :
    W.IsStrip U :=
  ⟨hWV.1.trans hVU.1, hWV.2.trans hVU.2⟩

end RudinSeq.Section

namespace Plane

open Chains
open RudinSeq (Section)

/-- `closure U \ U` consists of the two ends of `U`. -/
theorem closure_diff_carrier (U : Section Q) : closure U.carrier \ U.carrier = U.ends := by
  ext p
  rw [frontier_carrier, RudinSeq.Section.ends, mem_union, end₀_eq, end₁_eq]
  constructor
  · rintro ⟨x, y, hx | hx, hy, rfl⟩
    · exact Or.inl ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    · exact Or.inr ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  · rintro (⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ | ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩)
    · exact ⟨x, y, Or.inl hx, hy, rfl⟩
    · exact ⟨x, y, Or.inr hx, hy, rfl⟩

theorem ends_subset_closure (U : Section Q) : U.ends ⊆ closure U.carrier := by
  rw [← closure_diff_carrier]; exact sdiff_subset

/-- For `U ∈ G(S)`, `S` meets `closure U` only inside `U`. -/
theorem inter_closure_eq {S : Set E} {U : Section Q} (hU : U ∈ Q.G S) :
    S ∩ closure U.carrier = S ∩ U.carrier := by
  apply Subset.antisymm
  · rintro x ⟨hxS, hx⟩
    by_contra hxU
    have : x ∈ U.ends := by
      rw [← closure_diff_carrier]
      exact ⟨hx, fun h => hxU ⟨hxS, h⟩⟩
    exact hU.1.le_bot ⟨hxS, this⟩
  · exact inter_subset_inter_right _ subset_closure

/-- **A member of `G(S)` meets `S`.** -/
theorem G_inter_nonempty {S : Set E} {U : Section Q} (hU : U ∈ Q.G S) :
    (S ∩ U.carrier).Nonempty := by
  obtain ⟨-, A, B, hAB, hdisj, ⟨OA, hOA, hA⟩, ⟨OB, hOB, hB⟩, h0, h1⟩ := hU
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hU' : U.carrier = A ∪ B := by
    rw [← hAB]
    ext x
    refine ⟨fun hx => ⟨hx, fun hxS => ?_⟩, fun hx => hx.1⟩
    have : x ∈ S ∩ U.carrier := ⟨hxS, hx⟩
    rw [hne] at this
    exact this
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  set φ := (stage U.k).φ with hφ
  set H := heights U with hH
  set X := Ioo (U.i : ℝ) (U.j + 1) with hX
  set J : ℝ → Set E := fun y => φ '' (X ×ˢ {y}) with hJ
  have hJU : ∀ y ∈ H, J y ⊆ U.carrier := fun y hy => by
    rw [carrier_eq]; exact image_mono (prod_mono subset_rfl (singleton_subset_iff.2 hy))
  have hJI : ∀ y ∈ H, J y ⊆ Q.I := fun y hy => (hJU y hy).trans inter_subset_left
  have hJr : ∀ y ∈ H, X ×ˢ {y} ⊆ rect (stage U.k).L := fun y hy =>
    box_subset_rect U Ioo_subset_Icc_self (singleton_subset_iff.2 (heights_subset_Icc U hy))
  have hJc : ∀ y ∈ H, IsPreconnected (J y) := fun y hy =>
    (isPreconnected_Ioo.prod isPreconnected_singleton).image _
      ((stage U.k).emb.cont.mono (hJr y hy))
  set c : ℝ := ((U.i : ℝ) + (U.j + 1)) / 2 with hc
  have hcX : c ∈ X := ⟨by rw [hc]; linarith, by rw [hc]; linarith⟩
  have hgJ : ∀ y, φ (c, y) ∈ J y := fun y => ⟨(c, y), ⟨hcX, mem_singleton _⟩, rfl⟩
  have hAI : A ⊆ Q.I := hA ▸ inter_subset_left
  have hBI : B ⊆ Q.I := hB ▸ inter_subset_left
  -- each horizontal segment lies in `A` or in `B`
  have dich : ∀ y ∈ H, J y ⊆ A ∨ J y ⊆ B := by
    intro y hy
    have hcov : J y ⊆ OA ∪ OB := fun p hp => by
      rcases (hU' ▸ hJU y hy hp : p ∈ A ∪ B) with h | h
      · exact Or.inl (hA ▸ h : p ∈ Q.I ∩ OA).2
      · exact Or.inr (hB ▸ h : p ∈ Q.I ∩ OB).2
    have hemp : J y ∩ (OA ∩ OB) = ∅ := by
      ext p
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hp, hpA, hpB⟩
      exact hdisj.le_bot ⟨(hA ▸ ⟨hJI y hy hp, hpA⟩ : p ∈ A), (hB ▸ ⟨hJI y hy hp, hpB⟩ : p ∈ B)⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 (hJc y hy) OA OB hOA hOB hcov hemp with h | h
    · exact Or.inl fun p hp => (hA ▸ ⟨hJI y hy hp, h hp⟩ : p ∈ A)
    · exact Or.inr fun p hp => (hB ▸ ⟨hJI y hy hp, h hp⟩ : p ∈ B)
  have notboth : ∀ y, ¬ (J y ⊆ A ∧ J y ⊆ B) := fun y h =>
    hdisj.le_bot ⟨h.1 (hgJ y), h.2 (hgJ y)⟩
  -- the heights whose segment lies in `A` form a closed set
  have hg : ContinuousOn (fun y => φ (c, y)) (Icc 0 1) :=
    (stage U.k).emb.cont.comp (by fun_prop) fun y hy =>
      box_subset_rect U Ioo_subset_Icc_self (subset_refl _) ⟨hcX, hy⟩
  obtain ⟨u, hu, hpre⟩ := _root_.continuousOn_iff'.1 hg OB hOB
  have hHA : ∀ y ∈ H, (J y ⊆ A ↔ y ∉ u) := by
    intro y hy
    have hy01 := heights_subset_Icc U hy
    constructor
    · intro hA' hyu
      have : y ∈ (fun y => φ (c, y)) ⁻¹' OB ∩ Icc 0 1 := by rw [hpre]; exact ⟨hyu, hy01⟩
      have hB' : φ (c, y) ∈ B := hB ▸ ⟨hJI y hy (hgJ y), this.1⟩
      exact hdisj.le_bot ⟨hA' (hgJ y), hB'⟩
    · intro hyu
      rcases dich y hy with h | h
      · exact h
      · exfalso
        have : y ∈ (fun y => φ (c, y)) ⁻¹' OB ∩ Icc 0 1 :=
          ⟨(hB ▸ h (hgJ y) : φ (c, y) ∈ Q.I ∩ OB).2, hy01⟩
        rw [hpre] at this
        exact hyu this.1
  set HA := {y | y ∈ H ∧ J y ⊆ A} with hHAdef
  have hHAeq : HA = H ∩ uᶜ := by
    ext y
    exact ⟨fun h => ⟨h.1, (hHA y h.1).1 h.2⟩, fun h => ⟨h.1, (hHA y h.1).2 h.2⟩⟩
  have hHAc : IsCompact HA := by
    rw [hHAeq]
    exact (isCompact_heights U).inter_right hu.isClosed_compl
  have hCA : IsClosed (φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ HA)) :=
    ((isCompact_Icc.prod hHAc).image_of_continuousOn ((stage U.k).emb.cont.mono
      (box_subset_rect U subset_rfl fun y hy => heights_subset_Icc U hy.1))).isClosed
  -- every point of `U` lies on a segment, and the segments of points of `A` lie in `A`
  have hpt : ∀ p ∈ U.carrier, ∃ x ∈ X, ∃ y ∈ H, p = φ (x, y) := by
    intro p hp
    rw [carrier_eq] at hp
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hp
    exact ⟨x, hx, y, hy, rfl⟩
  have hsegA : ∀ x ∈ X, ∀ y ∈ H, φ (x, y) ∈ A → J y ⊆ A := by
    intro x hx y hy ha
    rcases dich y hy with h | h
    · exact h
    · exact absurd ⟨ha, h ⟨(x, y), ⟨hx, mem_singleton _⟩, rfl⟩⟩ (fun h' => hdisj.le_bot h')
  have hACA : A ⊆ φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ HA) := by
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := hpt p (hU' ▸ subset_union_left hp)
    exact ⟨(x, y), ⟨Ioo_subset_Icc_self hx, hy, hsegA x hx y hy hp⟩, rfl⟩
  -- the left end forces every height into `HA`
  have hall : ∀ y ∈ H, J y ⊆ A := by
    intro y hy
    have hp : φ ((U.i : ℝ), y) ∈ U.end₀ := by rw [end₀_eq]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩
    obtain ⟨⟨x', y'⟩, ⟨hx', hy'⟩, he⟩ := closure_minimal hACA hCA (h0 hp)
    have := (stage U.k).emb.inj
      (box_subset_rect U subset_rfl (fun y hy => heights_subset_Icc U hy.1) ⟨hx', hy'⟩)
      (box_subset_rect U (singleton_subset_iff.2 ⟨le_rfl, by linarith⟩)
        (singleton_subset_iff.2 (heights_subset_Icc U hy)) ⟨mem_singleton _, mem_singleton _⟩) he
    simp only [Prod.mk.injEq] at this
    rw [← this.2]
    exact hy'.2
  -- so `B` is empty, contradicting the right end
  have hBe : B = ∅ := by
    ext p
    simp only [mem_empty_iff_false, iff_false]
    intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := hpt p (hU' ▸ subset_union_right hp)
    exact hdisj.le_bot ⟨hall y hy ⟨(x, y), ⟨hx, mem_singleton _⟩, rfl⟩, hp⟩
  obtain ⟨y, hy⟩ := heights_nonempty U
  have hp : φ ((U.j : ℝ) + 1, y) ∈ U.end₁ := by rw [end₁_eq]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩
  have := h1 hp
  rw [hBe, closure_empty] at this
  exact this

end Plane

end Erdos910.Rudin
