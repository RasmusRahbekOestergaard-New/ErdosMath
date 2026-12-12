import Rudin.Continuum.Strips

/-!
# 1.5 (c), first part: strips of a member of `G(S)` belong to `G(S)`

Let `V` be a strip of `U`. By S1, `V` is a union of whole horizontal arcs of `U`, and each such
arc has one endpoint in each end of `V` (`strip_arc`). Let `P` be the set of heights of `U` whose
arc has its left endpoint in the left end of `V`, and `Q` the set of those whose arc has its left
endpoint in the right end of `V`. Then `V = V⁺ ∪ V⁻` (the arcs over `P` and over `Q`), the two
parts are open in `I`, and a splitting `U \ S = A ∪ B` for `U` gives the splitting
`V \ S = (A ∩ V⁺ ∪ B ∩ V⁻) ∪ (B ∩ V⁺ ∪ A ∩ V⁻)` for `V`.
-/

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

theorem isClosed_end₀ (W : Section Q) : IsClosed W.end₀ := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds W
  rw [end₀_eq]
  exact ((isCompact_singleton.prod (isCompact_heights W)).image_of_continuousOn
    ((stage W.k).emb.cont.mono (box_subset_rect W (singleton_subset_iff.2 ⟨le_rfl, by linarith⟩)
      (heights_subset_Icc W)))).isClosed

theorem isClosed_end₁ (W : Section Q) : IsClosed W.end₁ := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds W
  rw [end₁_eq]
  exact ((isCompact_singleton.prod (isCompact_heights W)).image_of_continuousOn
    ((stage W.k).emb.cont.mono (box_subset_rect W (singleton_subset_iff.2 ⟨by linarith, le_rfl⟩)
      (heights_subset_Icc W)))).isClosed

theorem disjoint_end₀_end₁ (W : Section Q) : Disjoint W.end₀ W.end₁ := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds W
  rw [end₀_eq, end₁_eq, Set.disjoint_left]
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ ⟨⟨x', y'⟩, ⟨hx', hy'⟩, he⟩
  rw [mem_singleton_iff] at hx hx'
  subst hx hx'
  have := (stage W.k).emb.inj
    (box_subset_rect W (singleton_subset_iff.2 ⟨by linarith, le_rfl⟩) (heights_subset_Icc W)
      (show ((W.j : ℝ) + 1, y') ∈ _ from ⟨rfl, hy'⟩))
    (box_subset_rect W (singleton_subset_iff.2 ⟨le_rfl, by linarith⟩) (heights_subset_Icc W)
      (show ((W.i : ℝ), y) ∈ _ from ⟨rfl, hy⟩)) he
  simp only [Prod.mk.injEq] at this
  linarith [this.1]

theorem closure_arc_subset (W : Section Q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    closure (arc W y) ⊆ (stage W.k).φ '' (Icc (W.i : ℝ) (W.j + 1) ×ˢ {y}) :=
  closure_minimal (image_mono (prod_mono Ioo_subset_Icc_self subset_rfl))
    ((isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
      ((stage W.k).emb.cont.mono (box_subset_rect W subset_rfl (singleton_subset_iff.2 hy)))).isClosed

theorem mem_closure_arc (W : Section Q) {x y : ℝ} (hx : x ∈ Icc (W.i : ℝ) (W.j + 1))
    (hy : y ∈ Icc (0 : ℝ) 1) : (stage W.k).φ (x, y) ∈ closure (arc W y) := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds W
  have hcl : closure (Ioo (W.i : ℝ) (W.j + 1) ×ˢ {y}) = Icc (W.i : ℝ) (W.j + 1) ×ˢ {y} := by
    rw [closure_prod_eq, closure_Ioo (by linarith), closure_singleton]
  have hsub : Icc (W.i : ℝ) (W.j + 1) ×ˢ {y} ⊆ rect (stage W.k).L :=
    box_subset_rect W subset_rfl (singleton_subset_iff.2 hy)
  unfold arc
  apply ContinuousOn.image_closure ((stage W.k).emb.cont.mono (hcl ▸ hsub))
  rw [hcl]
  exact ⟨(x, y), ⟨hx, rfl⟩, rfl⟩

/-- **The arcs of a strip.** If a point of `closure V` (in `V`'s own coordinates) lies on the
closure of an arc of `U`, then that arc lies in `V`, and its two endpoints lie in the two different
ends of `V`. -/
theorem strip_arc {U V : Section Q} (hV : V.IsStrip U) {t : ℝ} (ht : t ∈ heights U)
    (h : ∃ s ∈ heights V, ∃ x ∈ Icc (V.i : ℝ) (V.j + 1), (stage V.k).φ (x, s) ∈ closure (arc U t)) :
    arc U t ⊆ V.carrier ∧
      (((stage U.k).φ ((U.i : ℝ), t) ∈ V.end₀ ∧ (stage U.k).φ ((U.j : ℝ) + 1, t) ∈ V.end₁) ∨
       ((stage U.k).φ ((U.i : ℝ), t) ∈ V.end₁ ∧ (stage U.k).φ ((U.j : ℝ) + 1, t) ∈ V.end₀)) := by
  obtain ⟨s, hs, x, hx, hxt⟩ := h
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  obtain ⟨vi1, vij, vL⟩ := Section.bounds V
  have ht01 := heights_subset_Icc U ht
  have hs01 := heights_subset_Icc V hs
  have hinj := (stage U.k).emb.inj
  have hmidV : (stage V.k).φ ((V.i : ℝ) + 1 / 2, s) ∈ arc V s :=
    ⟨((V.i : ℝ) + 1 / 2, s), ⟨⟨by linarith, by linarith⟩, mem_singleton _⟩, rfl⟩
  have hmid := hV.1 (arc_subset_carrier V hs hmidV)
  rw [carrier_eq] at hmid
  obtain ⟨⟨x'', t''⟩, ⟨hx'', ht''⟩, he''⟩ := hmid
  have hVarc : arc V s ⊆ arc U t'' :=
    subset_arc U (isPreconnected_arc V hs01) ((arc_subset_carrier V hs).trans hV.1) ht''
      (by rw [he'']; exact hmidV) (Ioo_subset_Icc_self hx'')
  have hcl : closure (arc V s) ⊆ (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ {t''}) :=
    (closure_mono hVarc).trans (closure_arc_subset U (heights_subset_Icc U ht''))
  have htt : t'' = t := by
    obtain ⟨p1, hp1, he1⟩ := hcl (mem_closure_arc V hx hs01)
    obtain ⟨p2, hp2, he2⟩ := closure_arc_subset U ht01 hxt
    have := hinj (box_subset_rect U subset_rfl
      (singleton_subset_iff.2 (heights_subset_Icc U ht'')) hp1)
      (box_subset_rect U subset_rfl (singleton_subset_iff.2 ht01) hp2) (he1.trans he2.symm)
    have h1 : p1.2 = t'' := hp1.2
    have h2 : p2.2 = t := hp2.2
    rw [← h1, ← h2, this]
  subst htt
  refine ⟨subset_of_isStrip hV (isPreconnected_arc U ht01) (arc_subset_carrier U ht)
    ⟨_, hVarc hmidV, arc_subset_carrier V hs hmidV⟩, ?_⟩
  have key : ∀ z ∈ closure (arc V s), z ∈ V.ends →
      z = (stage U.k).φ ((U.i : ℝ), t'') ∨ z = (stage U.k).φ ((U.j : ℝ) + 1, t'') := by
    intro z hz hzE
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, rfl⟩ := hcl hz
    rw [mem_singleton_iff] at hy₀
    subst hy₀
    have hzU := (ends_subset U (hV.2 hzE)).2
    by_cases h1 : x₀ = U.i
    · left; rw [h1]
    by_cases h2 : x₀ = U.j + 1
    · right; rw [h2]
    exact absurd (arc_subset_carrier U ht ⟨_, ⟨⟨lt_of_le_of_ne hx₀.1 (Ne.symm h1),
      lt_of_le_of_ne hx₀.2 h2⟩, rfl⟩, rfl⟩) hzU
  have hp₀ : (stage V.k).φ ((V.i : ℝ), s) ∈ V.end₀ := by
    rw [end₀_eq]; exact ⟨((V.i : ℝ), s), ⟨mem_singleton _, hs⟩, rfl⟩
  have hp₁ : (stage V.k).φ ((V.j : ℝ) + 1, s) ∈ V.end₁ := by
    rw [end₁_eq]; exact ⟨((V.j : ℝ) + 1, s), ⟨mem_singleton _, hs⟩, rfl⟩
  have hc₀ := mem_closure_arc V ⟨le_rfl, by linarith⟩ hs01
  have hc₁ := mem_closure_arc V (x := (V.j : ℝ) + 1) ⟨by linarith, le_rfl⟩ hs01
  have hd := disjoint_end₀_end₁ V
  rcases key _ hc₀ (Or.inl hp₀) with h0 | h0 <;> rcases key _ hc₁ (Or.inr hp₁) with h1 | h1
  · exact (Set.disjoint_left.1 hd (h0 ▸ hp₀) (h1 ▸ hp₁)).elim
  · exact Or.inl ⟨h0 ▸ hp₀, h1 ▸ hp₁⟩
  · exact Or.inr ⟨h1 ▸ hp₁, h0 ▸ hp₀⟩
  · exact (Set.disjoint_left.1 hd (h0 ▸ hp₀) (h1 ▸ hp₁)).elim

theorem strip_arc_of_mem {U V : Section Q} (hV : V.IsStrip U) {t x : ℝ} (ht : t ∈ heights U)
    (hx : x ∈ Ioo (U.i : ℝ) (U.j + 1)) (hw : (stage U.k).φ (x, t) ∈ V.carrier) :
    arc U t ⊆ V.carrier ∧
      (((stage U.k).φ ((U.i : ℝ), t) ∈ V.end₀ ∧ (stage U.k).φ ((U.j : ℝ) + 1, t) ∈ V.end₁) ∨
       ((stage U.k).φ ((U.i : ℝ), t) ∈ V.end₁ ∧ (stage U.k).φ ((U.j : ℝ) + 1, t) ∈ V.end₀)) :=
  strip_arc hV ht (by
    have hw' := hw
    rw [carrier_eq] at hw'
    obtain ⟨⟨x', s⟩, ⟨hx', hs⟩, he⟩ := hw'
    exact ⟨s, hs, x', Ioo_subset_Icc_self hx', he ▸ subset_closure ⟨(x, t), ⟨hx, mem_singleton _⟩, rfl⟩⟩)

theorem strip_arc_of_end {U V : Section Q} (hV : V.IsStrip U) {t x : ℝ} (ht : t ∈ heights U)
    (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hw : (stage U.k).φ (x, t) ∈ V.ends) :
    arc U t ⊆ V.carrier ∧
      (((stage U.k).φ ((U.i : ℝ), t) ∈ V.end₀ ∧ (stage U.k).φ ((U.j : ℝ) + 1, t) ∈ V.end₁) ∨
       ((stage U.k).φ ((U.i : ℝ), t) ∈ V.end₁ ∧ (stage U.k).φ ((U.j : ℝ) + 1, t) ∈ V.end₀)) :=
  strip_arc hV ht (by
    obtain ⟨-, vij, -⟩ := Section.bounds V
    have hw' := hw
    rw [← closure_diff_carrier, frontier_carrier] at hw'
    obtain ⟨x', s, hx', hs, he⟩ := hw'
    refine ⟨s, hs, x', ?_, he ▸ mem_closure_arc U hx (heights_subset_Icc U ht)⟩
    rcases hx' with rfl | rfl
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩)

/-- **1.5 (c), first part.** Strips of a member of `G(S)` belong to `G(S)`. -/
theorem strip_mem_G {S : Set E} {U V : Section Q} (hU : U ∈ Q.G S) (hV : V.IsStrip U) :
    V ∈ Q.G S := by
  obtain ⟨hSU, AU, BU, hAB, hdisj, ⟨OA, hOA, hA⟩, ⟨OB, hOB, hB⟩, h0, h1⟩ := hU
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  have hinj := (stage U.k).emb.inj
  have hbox : ∀ {s t : Set ℝ}, s ⊆ Icc (U.i : ℝ) (U.j + 1) → t ⊆ heights U →
      s ×ˢ t ⊆ rect (stage U.k).L := fun hs ht =>
    box_subset_rect U hs (ht.trans (heights_subset_Icc U))
  have haI : (U.i : ℝ) ∈ Icc (U.i : ℝ) (U.j + 1) := ⟨le_rfl, by linarith⟩
  have hbI : (U.j : ℝ) + 1 ∈ Icc (U.i : ℝ) (U.j + 1) := ⟨by linarith, le_rfl⟩
  have hAU : AU ⊆ U.carrier \ S := fun w hw => by rw [hAB]; exact Or.inl hw
  have hBU : BU ⊆ U.carrier \ S := fun w hw => by rw [hAB]; exact Or.inr hw
  -- the two orientations
  obtain ⟨P, hP⟩ : ∃ P : Set ℝ,
      P = {t | t ∈ heights U ∧ (stage U.k).φ ((U.i : ℝ), t) ∈ V.end₀} := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Set ℝ,
      R = {t | t ∈ heights U ∧ (stage U.k).φ ((U.i : ℝ), t) ∈ V.end₁} := ⟨_, rfl⟩
  have hPH : P ⊆ heights U := by rw [hP]; exact fun t ht => ht.1
  have hRH : R ⊆ heights U := by rw [hR]; exact fun t ht => ht.1
  have hPR : Disjoint P R := by
    rw [hP, hR, Set.disjoint_left]
    exact fun t ht ht' => Set.disjoint_left.1 (disjoint_end₀_end₁ V) ht.2 ht'.2
  have hcont : ContinuousOn (fun t => (stage U.k).φ ((U.i : ℝ), t)) (heights U) :=
    (stage U.k).emb.cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => hbox (singleton_subset_iff.2 haI) subset_rfl
        (show ((U.i : ℝ), t) ∈ _ from ⟨rfl, ht⟩))
  have hPc : IsClosed P := by
    rw [hP]; exact hcont.preimage_isClosed_of_isClosed (isCompact_heights U).isClosed
      (isClosed_end₀ V)
  have hRc : IsClosed R := by
    rw [hR]; exact hcont.preimage_isClosed_of_isClosed (isCompact_heights U).isClosed
      (isClosed_end₁ V)
  obtain ⟨Vp, hVp⟩ : ∃ Vp : Set E,
      Vp = (stage U.k).φ '' (Ioo (U.i : ℝ) (U.j + 1) ×ˢ P) := ⟨_, rfl⟩
  obtain ⟨Vm, hVm⟩ : ∃ Vm : Set E,
      Vm = (stage U.k).φ '' (Ioo (U.i : ℝ) (U.j + 1) ×ˢ R) := ⟨_, rfl⟩
  -- `V = V⁺ ∪ V⁻`
  have hVeq : V.carrier = Vp ∪ Vm := by
    apply Subset.antisymm
    · intro w hw
      have hwU := hV.1 hw
      rw [carrier_eq] at hwU
      obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hwU
      rcases (strip_arc_of_mem hV ht hx hw).2 with ⟨h, -⟩ | ⟨h, -⟩
      · left; rw [hVp]; exact ⟨(x, t), ⟨hx, by rw [hP]; exact ⟨ht, h⟩⟩, rfl⟩
      · right; rw [hVm]; exact ⟨(x, t), ⟨hx, by rw [hR]; exact ⟨ht, h⟩⟩, rfl⟩
    · rintro w (hw | hw)
      · rw [hVp] at hw
        obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hw
        rw [hP] at ht
        exact (strip_arc_of_end hV ht.1 haI (Or.inl ht.2)).1 ⟨_, ⟨hx, rfl⟩, rfl⟩
      · rw [hVm] at hw
        obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hw
        rw [hR] at ht
        exact (strip_arc_of_end hV ht.1 haI (Or.inr ht.2)).1 ⟨_, ⟨hx, rfl⟩, rfl⟩
  have hVpV : Vp ⊆ V.carrier := by rw [hVeq]; exact subset_union_left
  have hVmV : Vm ⊆ V.carrier := by rw [hVeq]; exact subset_union_right
  -- closures of the two parts
  have hclp : closure Vp ⊆ (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ P) := by
    rw [hVp]
    exact closure_minimal (image_mono (prod_mono Ioo_subset_Icc_self subset_rfl))
      ((isCompact_Icc.prod ((isCompact_heights U).of_isClosed_subset hPc hPH)).image_of_continuousOn
        ((stage U.k).emb.cont.mono (hbox subset_rfl hPH))).isClosed
  have hclm : closure Vm ⊆ (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ R) := by
    rw [hVm]
    exact closure_minimal (image_mono (prod_mono Ioo_subset_Icc_self subset_rfl))
      ((isCompact_Icc.prod ((isCompact_heights U).of_isClosed_subset hRc hRH)).image_of_continuousOn
        ((stage U.k).emb.cont.mono (hbox subset_rfl hRH))).isClosed
  have hnotm : ∀ t ∈ P, ∀ x ∈ Icc (U.i : ℝ) (U.j + 1),
      (stage U.k).φ (x, t) ∉ closure Vm := by
    intro t ht x hx hcl
    obtain ⟨⟨x', t'⟩, ⟨hx', ht'⟩, he⟩ := hclm hcl
    have := hinj (hbox subset_rfl hRH ⟨hx', ht'⟩) (hbox subset_rfl hPH ⟨hx, ht⟩) he
    simp only [Prod.mk.injEq] at this
    exact Set.disjoint_left.1 hPR ht (this.2 ▸ ht')
  have hnotp : ∀ t ∈ R, ∀ x ∈ Icc (U.i : ℝ) (U.j + 1),
      (stage U.k).φ (x, t) ∉ closure Vp := by
    intro t ht x hx hcl
    obtain ⟨⟨x', t'⟩, ⟨hx', ht'⟩, he⟩ := hclp hcl
    have := hinj (hbox subset_rfl hPH ⟨hx', ht'⟩) (hbox subset_rfl hRH ⟨hx, ht⟩) he
    simp only [Prod.mk.injEq] at this
    exact Set.disjoint_left.1 hPR (this.2 ▸ ht') ht
  have hVp' : Vp = Q.I ∩ (interior V.links ∩ (closure Vm)ᶜ) := by
    ext w
    constructor
    · intro hw
      have hwV := hVpV hw
      rw [hVp] at hw
      obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hw
      exact ⟨hwV.1, hwV.2, hnotm t ht x (Ioo_subset_Icc_self hx)⟩
    · rintro ⟨hI, hint, hcl⟩
      have : w ∈ Vp ∪ Vm := by rw [← hVeq]; exact ⟨hI, hint⟩
      exact this.resolve_right fun h => hcl (subset_closure h)
  have hVm' : Vm = Q.I ∩ (interior V.links ∩ (closure Vp)ᶜ) := by
    ext w
    constructor
    · intro hw
      have hwV := hVmV hw
      rw [hVm] at hw
      obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hw
      exact ⟨hwV.1, hwV.2, hnotp t ht x (Ioo_subset_Icc_self hx)⟩
    · rintro ⟨hI, hint, hcl⟩
      have : w ∈ Vp ∪ Vm := by rw [← hVeq]; exact ⟨hI, hint⟩
      exact this.resolve_left fun h => hcl (subset_closure h)
  -- the heights of `V` form a relatively open set of heights of `U`
  have hloc : ∀ t ∈ P ∪ R, ∃ ε > 0, ∀ t' ∈ heights U, dist t' t < ε → t' ∈ P ∪ R := by
    intro t ht
    have htH : t ∈ heights U := by rcases ht with ht | ht; exacts [hPH ht, hRH ht]
    set c₀ : ℝ := ((U.i : ℝ) + (U.j + 1)) / 2
    have hc₀ : c₀ ∈ Ioo (U.i : ℝ) (U.j + 1) := ⟨by simp only [c₀]; linarith,
      by simp only [c₀]; linarith⟩
    have hw : (stage U.k).φ (c₀, t) ∈ V.carrier := by
      rw [hVeq]
      rcases ht with ht | ht
      · left; rw [hVp]; exact ⟨_, ⟨hc₀, ht⟩, rfl⟩
      · right; rw [hVm]; exact ⟨_, ⟨hc₀, ht⟩, rfl⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hw.2
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuousOn_iff.1 (stage U.k).emb.cont _
      (hbox Ioo_subset_Icc_self subset_rfl (show (c₀, t) ∈ _ from ⟨hc₀, htH⟩)) r hr
    refine ⟨δ, hδ, fun t' ht' hd => ?_⟩
    have hmem : (stage U.k).φ (c₀, t') ∈ U.carrier := by
      rw [carrier_eq]; exact ⟨_, ⟨hc₀, ht'⟩, rfl⟩
    have hint : (stage U.k).φ (c₀, t') ∈ interior V.links := by
      apply hball
      rw [mem_ball]
      apply hδc _ (hbox Ioo_subset_Icc_self subset_rfl (show (c₀, t') ∈ _ from ⟨hc₀, ht'⟩))
      rw [Prod.dist_eq, dist_self]
      exact max_lt hδ hd
    have : (stage U.k).φ (c₀, t') ∈ Vp ∪ Vm := by rw [← hVeq]; exact ⟨hmem.1, hint⟩
    rcases this with h | h
    · rw [hVp] at h
      obtain ⟨⟨x'', t''⟩, ⟨hx'', ht''⟩, he⟩ := h
      have := hinj (hbox Ioo_subset_Icc_self hPH ⟨hx'', ht''⟩)
        (hbox Ioo_subset_Icc_self subset_rfl ⟨hc₀, ht'⟩) he
      simp only [Prod.mk.injEq] at this
      exact Or.inl (this.2 ▸ ht'')
    · rw [hVm] at h
      obtain ⟨⟨x'', t''⟩, ⟨hx'', ht''⟩, he⟩ := h
      have := hinj (hbox Ioo_subset_Icc_self hRH ⟨hx'', ht''⟩)
        (hbox Ioo_subset_Icc_self subset_rfl ⟨hc₀, ht'⟩) he
      simp only [Prod.mk.injEq] at this
      exact Or.inr (this.2 ▸ ht'')
  -- points over `P ∪ R` are away from `U \ V`
  have hfar : ∀ t ∈ P ∪ R, ∀ x ∈ Icc (U.i : ℝ) (U.j + 1),
      (stage U.k).φ (x, t) ∉ closure (U.carrier \ V.carrier) := by
    intro t ht x hx hcl
    have htH : t ∈ heights U := by rcases ht with ht | ht; exacts [hPH ht, hRH ht]
    set K := closure (heights U \ (P ∪ R))
    have hKH : K ⊆ heights U :=
      closure_minimal sdiff_subset (isCompact_heights U).isClosed
    have hsub : U.carrier \ V.carrier ⊆ (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ K) := by
      rintro w ⟨hwU, hwV⟩
      rw [carrier_eq] at hwU
      obtain ⟨⟨x', t'⟩, ⟨hx', ht'⟩, rfl⟩ := hwU
      refine ⟨(x', t'), ⟨Ioo_subset_Icc_self hx', subset_closure ⟨ht', fun h => hwV ?_⟩⟩, rfl⟩
      rw [hVeq]
      rcases h with h | h
      · left; rw [hVp]; exact ⟨_, ⟨hx', h⟩, rfl⟩
      · right; rw [hVm]; exact ⟨_, ⟨hx', h⟩, rfl⟩
    have hKc : IsClosed ((stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ K)) :=
      ((isCompact_Icc.prod ((isCompact_heights U).of_isClosed_subset isClosed_closure
        hKH)).image_of_continuousOn ((stage U.k).emb.cont.mono (hbox subset_rfl hKH))).isClosed
    obtain ⟨⟨x', t'⟩, ⟨hx', ht'⟩, he⟩ := closure_minimal hsub hKc hcl
    have := hinj (hbox subset_rfl hKH ⟨hx', ht'⟩) (hbox subset_rfl subset_rfl ⟨hx, htH⟩) he
    simp only [Prod.mk.injEq] at this
    rw [this.2] at ht'
    obtain ⟨ε, hε, hεt⟩ := hloc t ht
    obtain ⟨t'', ht'', hd⟩ := Metric.mem_closure_iff.1 ht' ε hε
    exact ht''.2 (hεt t'' ht''.1 (by rw [dist_comm]; exact hd))
  -- neighbourhoods of the endpoints
  have hGp : ∀ t ∈ P, ∀ x ∈ Icc (U.i : ℝ) (U.j + 1), ∃ G : Set E, IsOpen G ∧
      (stage U.k).φ (x, t) ∈ G ∧ G ∩ U.carrier ⊆ Vp := by
    intro t ht x hx
    refine ⟨(closure Vm)ᶜ ∩ (closure (U.carrier \ V.carrier))ᶜ,
      isClosed_closure.isOpen_compl.inter isClosed_closure.isOpen_compl,
      ⟨hnotm t ht x hx, hfar t (Or.inl ht) x hx⟩, ?_⟩
    rintro w ⟨⟨hw1, hw2⟩, hwU⟩
    have hwV : w ∈ V.carrier := by
      by_contra h; exact hw2 (subset_closure ⟨hwU, h⟩)
    rw [hVeq] at hwV
    exact hwV.resolve_right fun h => hw1 (subset_closure h)
  have hGm : ∀ t ∈ R, ∀ x ∈ Icc (U.i : ℝ) (U.j + 1), ∃ G : Set E, IsOpen G ∧
      (stage U.k).φ (x, t) ∈ G ∧ G ∩ U.carrier ⊆ Vm := by
    intro t ht x hx
    refine ⟨(closure Vp)ᶜ ∩ (closure (U.carrier \ V.carrier))ᶜ,
      isClosed_closure.isOpen_compl.inter isClosed_closure.isOpen_compl,
      ⟨hnotp t ht x hx, hfar t (Or.inr ht) x hx⟩, ?_⟩
    rintro w ⟨⟨hw1, hw2⟩, hwU⟩
    have hwV : w ∈ V.carrier := by
      by_contra h; exact hw2 (subset_closure ⟨hwU, h⟩)
    rw [hVeq] at hwV
    exact hwV.resolve_left fun h => hw1 (subset_closure h)
  have hclos : ∀ {Y W' : Set E} {z : E}, z ∈ closure Y → Y ⊆ U.carrier →
      (∃ G : Set E, IsOpen G ∧ z ∈ G ∧ G ∩ U.carrier ⊆ W') → z ∈ closure (Y ∩ W') := by
    intro Y W' z hz hYU ⟨G, hG, hzG, hGW⟩
    rw [_root_.mem_closure_iff] at hz ⊢
    intro o ho hzo
    obtain ⟨w, ⟨hwo, hwG⟩, hwY⟩ := hz (o ∩ G) (ho.inter hG) ⟨hzo, hzG⟩
    exact ⟨w, hwo, hwY, hGW ⟨hwG, hYU hwY⟩⟩
  have hAU' : AU ⊆ U.carrier := fun w hw => (hAU hw).1
  have hBU' : BU ⊆ U.carrier := fun w hw => (hBU hw).1
  refine ⟨hSU.mono_right hV.2, (AU ∩ Vp) ∪ (BU ∩ Vm), (BU ∩ Vp) ∪ (AU ∩ Vm), ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨hwV, hwS⟩
      have hwAB : w ∈ AU ∪ BU := by rw [← hAB]; exact ⟨hV.1 hwV, hwS⟩
      rw [hVeq] at hwV
      rcases hwAB with ha | hb <;> rcases hwV with hp | hm
      · exact Or.inl (Or.inl ⟨ha, hp⟩)
      · exact Or.inr (Or.inr ⟨ha, hm⟩)
      · exact Or.inr (Or.inl ⟨hb, hp⟩)
      · exact Or.inl (Or.inr ⟨hb, hm⟩)
    · rintro ((⟨ha, hp⟩ | ⟨hb, hm⟩) | (⟨hb, hp⟩ | ⟨ha, hm⟩))
      · exact ⟨hVpV hp, (hAU ha).2⟩
      · exact ⟨hVmV hm, (hBU hb).2⟩
      · exact ⟨hVpV hp, (hBU hb).2⟩
      · exact ⟨hVmV hm, (hAU ha).2⟩
  · rw [Set.disjoint_left]
    rintro w (⟨ha, hp⟩ | ⟨hb, hm⟩) (⟨hb', hp'⟩ | ⟨ha', hm'⟩)
    · exact Set.disjoint_left.1 hdisj ha hb'
    · rw [hVm'] at hm'; exact hm'.2.2 (subset_closure hp)
    · rw [hVm'] at hm; exact hm.2.2 (subset_closure hp')
    · exact Set.disjoint_left.1 hdisj ha' hb
  · refine ⟨OA ∩ (interior V.links ∩ (closure Vm)ᶜ) ∪ OB ∩ (interior V.links ∩ (closure Vp)ᶜ),
      (hOA.inter (isOpen_interior.inter isClosed_closure.isOpen_compl)).union
        (hOB.inter (isOpen_interior.inter isClosed_closure.isOpen_compl)), ?_⟩
    ext w
    constructor
    · rintro (⟨ha, hp⟩ | ⟨hb, hm⟩)
      · rw [hA] at ha; rw [hVp'] at hp; exact ⟨ha.1, Or.inl ⟨ha.2, hp.2⟩⟩
      · rw [hB] at hb; rw [hVm'] at hm; exact ⟨hb.1, Or.inr ⟨hb.2, hm.2⟩⟩
    · rintro ⟨hI, ⟨ho, hp⟩ | ⟨ho, hm⟩⟩
      · left; rw [hA, hVp']; exact ⟨⟨hI, ho⟩, hI, hp⟩
      · right; rw [hB, hVm']; exact ⟨⟨hI, ho⟩, hI, hm⟩
  · refine ⟨OB ∩ (interior V.links ∩ (closure Vm)ᶜ) ∪ OA ∩ (interior V.links ∩ (closure Vp)ᶜ),
      (hOB.inter (isOpen_interior.inter isClosed_closure.isOpen_compl)).union
        (hOA.inter (isOpen_interior.inter isClosed_closure.isOpen_compl)), ?_⟩
    ext w
    constructor
    · rintro (⟨hb, hp⟩ | ⟨ha, hm⟩)
      · rw [hB] at hb; rw [hVp'] at hp; exact ⟨hb.1, Or.inl ⟨hb.2, hp.2⟩⟩
      · rw [hA] at ha; rw [hVm'] at hm; exact ⟨ha.1, Or.inr ⟨ha.2, hm.2⟩⟩
    · rintro ⟨hI, ⟨ho, hp⟩ | ⟨ho, hm⟩⟩
      · left; rw [hB, hVp']; exact ⟨⟨hI, ho⟩, hI, hp⟩
      · right; rw [hA, hVm']; exact ⟨⟨hI, ho⟩, hI, hm⟩
  · intro z hz
    rcases hV.2 (Or.inl hz) with hz0 | hz1
    · have hz0' := hz0
      rw [end₀_eq] at hz0'
      obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hz0'
      rw [mem_singleton_iff] at hx
      subst hx
      have htP : t ∈ P := by rw [hP]; exact ⟨ht, hz⟩
      exact closure_mono subset_union_left (hclos (h0 hz0) hAU' (hGp t htP _ haI))
    · have hz1' := hz1
      rw [end₁_eq] at hz1'
      obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hz1'
      rw [mem_singleton_iff] at hx
      subst hx
      have htR : t ∈ R := by
        rw [hR]
        refine ⟨ht, ?_⟩
        rcases (strip_arc_of_end hV ht hbI (Or.inl hz)).2 with ⟨-, h⟩ | ⟨h, -⟩
        · exact (Set.disjoint_left.1 (disjoint_end₀_end₁ V) hz h).elim
        · exact h
      exact closure_mono subset_union_right (hclos (h1 hz1) hBU' (hGm t htR _ hbI))
  · intro z hz
    rcases hV.2 (Or.inr hz) with hz0 | hz1
    · have hz0' := hz0
      rw [end₀_eq] at hz0'
      obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hz0'
      rw [mem_singleton_iff] at hx
      subst hx
      have htR : t ∈ R := by rw [hR]; exact ⟨ht, hz⟩
      exact closure_mono subset_union_right (hclos (h0 hz0) hAU' (hGm t htR _ haI))
    · have hz1' := hz1
      rw [end₁_eq] at hz1'
      obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hz1'
      rw [mem_singleton_iff] at hx
      subst hx
      have htP : t ∈ P := by
        rw [hP]
        refine ⟨ht, ?_⟩
        rcases (strip_arc_of_end hV ht hbI (Or.inr hz)).2 with ⟨h, -⟩ | ⟨-, h⟩
        · exact h
        · exact (Set.disjoint_left.1 (disjoint_end₀_end₁ V) h hz).elim
      exact closure_mono subset_union_left (hclos (h1 hz1) hBU' (hGp t htP _ hbI))

end Plane

end

end Erdos910.Rudin
