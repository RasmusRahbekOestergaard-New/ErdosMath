import Rudin.Continuum.BlockSec

/-!
# Tools for Lemma 3

Small facts about boxes used in the construction of Lemma 3: relatively open sets of heights,
shrinking a box in `G(S)` to fewer heights, and a criterion for a section to lie in `G(S)`.
-/

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section tools

variable {U : Section Q}

theorem RelOpen.exists_open {C : Set ℝ} (hC : RelOpen U C) :
    ∃ O : Set ℝ, IsOpen O ∧ C = heights U ∩ O := by
  choose! ε hε hεC using hC.2
  refine ⟨⋃ y ∈ C, Ioo (y - ε y) (y + ε y), isOpen_biUnion fun _ _ => isOpen_Ioo,
    Subset.antisymm (fun y hy => ⟨hC.1 hy, mem_biUnion hy ⟨by linarith [hε y hy],
      by linarith [hε y hy]⟩⟩) ?_⟩
  rintro y' ⟨hy'H, hy'O⟩
  obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.1 hy'O
  exact hεC y hy y' hy'H (by rw [abs_lt]; constructor <;> linarith [hy'.1, hy'.2])

/-- A set of heights whose region is open in `I` is open in `H`. -/
theorem relOpen_of_region {C : Set ℝ} (hCH : C ⊆ heights U) {x₁ x₂ : ℝ}
    (h1 : (U.i : ℝ) ≤ x₁) (h12 : x₁ < x₂) (h2 : x₂ ≤ U.j + 1) {O : Set E} (hO : IsOpen O)
    (hR : Q.I ∩ O = (stage U.k).φ '' (Ioo x₁ x₂ ×ˢ C)) : RelOpen U C := by
  refine ⟨hCH, fun y hy => ?_⟩
  set xm := (x₁ + x₂) / 2 with hxm
  have hxmI : xm ∈ Icc (U.i : ℝ) (U.j + 1) := ⟨by linarith, by linarith⟩
  have hz : (stage U.k).φ (xm, y) ∈ O := by
    have : (stage U.k).φ (xm, y) ∈ Q.I ∩ O := by
      rw [hR]; exact ⟨(xm, y), ⟨⟨by linarith, by linarith⟩, hy⟩, rfl⟩
    exact this.2
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO _ hz
  obtain ⟨δ, hδ, hc⟩ := cont_U U hxmI (heights_subset_Icc U (hCH hy)) hρ
  refine ⟨δ, hδ, fun y' hy' hyy => ?_⟩
  have hmem : (stage U.k).φ (xm, y') ∈ Q.I ∩ O :=
    ⟨mem_I_of_heights U hxmI hy', hball (hc xm y' hxmI (heights_subset_Icc U hy')
      (by simpa using hδ) hyy)⟩
  rw [hR] at hmem
  obtain ⟨⟨x'', y''⟩, ⟨hx'', hy''⟩, he⟩ := hmem
  have := φ_inj_U U ⟨by linarith [hx''.1], by linarith [hx''.2]⟩
    (heights_subset_Icc U (hCH hy'')) hxmI (heights_subset_Icc U hy') he
  rw [← this.2]; exact hy''

/-- A point at the end of a horizontal segment lies in the closure of the segment. -/
theorem mem_closure_of_seg {X : Set E} {x₀ s y : ℝ} (hs : x₀ < s)
    (hx : Icc x₀ s ⊆ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1)
    (h : ∀ x ∈ Ioo x₀ s, (stage U.k).φ (x, y) ∈ X) : (stage U.k).φ (x₀, y) ∈ closure X := by
  have hcont : ContinuousOn (fun t : ℝ => (stage U.k).φ (t, y)) (Icc x₀ s) :=
    (stage U.k).emb.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => mem_rect_U U (hx ht) hy)
  have hmem : x₀ ∈ closure (Ioo x₀ s) := by
    rw [closure_Ioo hs.ne]; exact ⟨le_rfl, hs.le⟩
  refine closure_mono ?_ (ContinuousWithinAt.mem_closure_image
    (f := fun t : ℝ => (stage U.k).φ (t, y)) ?_ hmem)
  · rintro _ ⟨t, ht, rfl⟩; exact h t ht
  · exact (hcont x₀ ⟨le_rfl, hs.le⟩).mono Ioo_subset_Icc_self

/-- The same, for the right end point of a segment. -/
theorem mem_closure_of_seg' {X : Set E} {x₀ s y : ℝ} (hs : s < x₀)
    (hx : Icc s x₀ ⊆ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1)
    (h : ∀ x ∈ Ioo s x₀, (stage U.k).φ (x, y) ∈ X) : (stage U.k).φ (x₀, y) ∈ closure X := by
  have hcont : ContinuousOn (fun t : ℝ => (stage U.k).φ (t, y)) (Icc s x₀) :=
    (stage U.k).emb.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => mem_rect_U U (hx ht) hy)
  have hmem : x₀ ∈ closure (Ioo s x₀) := by
    rw [closure_Ioo hs.ne]; exact ⟨hs.le, le_rfl⟩
  refine closure_mono ?_ (ContinuousWithinAt.mem_closure_image
    (f := fun t : ℝ => (stage U.k).φ (t, y)) ?_ hmem)
  · rintro _ ⟨t, ht, rfl⟩; exact h t ht
  · exact (hcont x₀ ⟨hs.le, le_rfl⟩).mono Ioo_subset_Icc_self

/-- Shrinking the heights of a box in `G(S)` keeps it in `G(S)`. -/
theorem GB.mono {S : Set E} {β : Box} (hSc : IsClosed S) (hβ : β.Ok U) (hG : GB U S β)
    {C' : Set ℝ} (hC' : RelOpen U C') (hCC : C' ⊆ β.C) : GB U S ⟨β.a, β.b, C'⟩ := by
  obtain ⟨hSe, A', B', hsp⟩ := hG
  have hsp' := hsp
  obtain ⟨hAB, hd, ⟨OA, hOA, hA⟩, ⟨OB, hOB, hB⟩, -, -⟩ := hsp'
  set β' : Box := ⟨β.a, β.b, C'⟩ with hβ'def
  have hβ' : β'.Ok U := ⟨hβ.1, hβ.2.1, hβ.2.2.1, hC'⟩
  obtain ⟨O', hO', hreg'⟩ := hβ'.reg_eq
  have hsub : β'.reg U ⊆ β.reg U := image_mono (prod_mono subset_rfl hCC)
  have he0 : β'.e0 U ⊆ β.e0 U := image_mono (prod_mono subset_rfl hCC)
  have he1 : β'.e1 U ⊆ β.e1 U := image_mono (prod_mono subset_rfl hCC)
  refine ⟨hSe.mono_right (union_subset_union he0 he1), A' ∩ β'.reg U, B' ∩ β'.reg U,
    ?_, hd.mono inter_subset_left inter_subset_left,
    ⟨OA ∩ O', hOA.inter hO', by rw [hA, hreg']; ext; simp only [mem_inter_iff]; tauto⟩,
    ⟨OB ∩ O', hOB.inter hO', by rw [hB, hreg']; ext; simp only [mem_inter_iff]; tauto⟩, ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨hw, hwS⟩
      have : w ∈ A' ∪ B' := by rw [← hAB]; exact ⟨hsub hw, hwS⟩
      rcases this with h | h
      exacts [Or.inl ⟨h, hw⟩, Or.inr ⟨h, hw⟩]
    · rintro (⟨h, hw⟩ | ⟨h, hw⟩)
      · have : w ∈ A' ∪ B' := Or.inl h
        rw [← hAB] at this; exact ⟨hw, this.2⟩
      · have : w ∈ A' ∪ B' := Or.inr h
        rw [← hAB] at this; exact ⟨hw, this.2⟩
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [mem_singleton_iff] at hx; subst hx
    obtain ⟨η, hη, hnear⟩ := near_e0 hSc hβ hSe hsp (hCC hy)
    set s := min (β.a + η) β.b with hsdef
    have hs : β.a < s := lt_min (by linarith) hβ.2.1
    refine mem_closure_of_seg hs (fun t ht => hβ.a_mem ⟨ht.1, ht.2.trans (min_le_right _ _)⟩)
      (hβ.y_mem (hCC hy)) fun x hx => ⟨hnear x ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩ y (hCC hy)
        (by simpa using hη), ⟨(x, y), ⟨⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩, hy⟩, rfl⟩⟩
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [mem_singleton_iff] at hx; subst hx
    obtain ⟨η, hη, hnear⟩ := near_e1 hSc hβ hSe hsp (hCC hy)
    set s := max (β.b - η) β.a with hsdef
    have hs : s < β.b := max_lt (by linarith) hβ.2.1
    refine mem_closure_of_seg' hs (fun t ht => hβ.a_mem ⟨(le_max_right _ _).trans ht.1, ht.2⟩)
      (hβ.y_mem (hCC hy)) fun x hx => ⟨hnear x ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩ y (hCC hy)
        (by simpa using hη), ⟨(x, y), ⟨⟨(le_max_right _ _).trans_lt hx.1, hx.2⟩, hy⟩, rfl⟩⟩

/-- A criterion for `W ∈ G(S)`: two disjoint parts, open in `I` and missing `S`, cover
`W \ S`, and the two ends of `W` lie in the closures of the parts of `W` in them. -/
theorem mem_G_of_parts {W : Section Q} {S P₀ P₁ : Set E} (hP0 : ∃ O, IsOpen O ∧ P₀ = Q.I ∩ O)
    (hP1 : ∃ O, IsOpen O ∧ P₁ = Q.I ∩ O) (hd : Disjoint P₀ P₁) (hSP : Disjoint S (P₀ ∪ P₁))
    (hcov : W.carrier \ S ⊆ P₀ ∪ P₁) (hS : Disjoint S W.ends)
    (h0 : W.end₀ ⊆ closure (W.carrier ∩ P₀)) (h1 : W.end₁ ⊆ closure (W.carrier ∩ P₁)) :
    W ∈ Q.G S := by
  obtain ⟨O₀, hO₀, rfl⟩ := hP0
  obtain ⟨O₁, hO₁, rfl⟩ := hP1
  refine ⟨hS, W.carrier ∩ (Q.I ∩ O₀), W.carrier ∩ (Q.I ∩ O₁), ?_,
    hd.mono inter_subset_right inter_subset_right,
    ⟨interior W.links ∩ O₀, isOpen_interior.inter hO₀, ?_⟩,
    ⟨interior W.links ∩ O₁, isOpen_interior.inter hO₁, ?_⟩, h0, h1⟩
  · ext w
    constructor
    · rintro ⟨hw, hwS⟩
      rcases hcov ⟨hw, hwS⟩ with h | h
      exacts [Or.inl ⟨hw, h⟩, Or.inr ⟨hw, h⟩]
    · rintro (⟨hw, h⟩ | ⟨hw, h⟩)
      · exact ⟨hw, fun hS' => Set.disjoint_left.1 hSP hS' (Or.inl h)⟩
      · exact ⟨hw, fun hS' => Set.disjoint_left.1 hSP hS' (Or.inr h)⟩
  · ext w; simp only [Section.carrier, mem_inter_iff]; tauto
  · ext w; simp only [Section.carrier, mem_inter_iff]; tauto

/-- **Density of `B`.** If a box is in `G(S)` and every section in `G(S)` meets `B`, then over
every nonempty open set of heights of the box there is a point of `B` inside the box. -/
theorem exists_B_point {S B : Set E} (hSc : IsClosed S) {β : Box} (hβ : β.Ok U)
    (hG : GB U S β) (hlam : ∀ W ∈ Q.G S, (W.carrier ∩ B).Nonempty) {O' : Set ℝ}
    (hO' : RelOpen U O') (hOC : O' ⊆ β.C) {y₀ : ℝ} (hy₀ : y₀ ∈ O') :
    ∃ x y, x ∈ Ioo β.a β.b ∧ y ∈ O' ∧ (stage U.k).φ (x, y) ∈ B := by
  obtain ⟨hSe, A', B', hsp⟩ := hG
  have hsp' := hsp
  obtain ⟨hAB, hd, hA, hB, -, -⟩ := hsp'
  have hβ' := hβ
  obtain ⟨hab0, hab, hb0, hC⟩ := hβ'
  obtain ⟨η₀, hη₀, hn0⟩ := near_e0 hSc hβ hSe hsp (hOC hy₀)
  obtain ⟨η₁, hη₁, hn1⟩ := near_e1 hSc hβ hSe hsp (hOC hy₀)
  obtain ⟨εO, hεO, hOsub⟩ := hO'.mono_heights hy₀
  set η := min (min η₀ η₁) (min εO ((β.b - β.a) / 2)) with hηdef
  have hη : 0 < η := lt_min (lt_min hη₀ hη₁) (lt_min hεO (by linarith))
  have hη0 : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hη1 : η ≤ η₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hηO : η ≤ εO := (min_le_right _ _).trans (min_le_left _ _)
  have hηw : η ≤ (β.b - β.a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨W, u, v, g, hor, -, -, hsub, himg, hend⟩ := exists_block U (hC.1 (hOC hy₀))
    (x₁ := β.a + η / 2) (x₂ := β.b - η / 2) (by linarith) (by linarith) (by linarith)
    (show 0 < η / 4 by linarith)
  set Y := g '' heights W with hYdef
  have hYO : Y ⊆ O' := fun y hy => hOsub ⟨(hsub hy).1, by linarith [(hsub hy).2.1],
    by linarith [(hsub hy).2.2]⟩
  have hYC : Y ⊆ β.C := hYO.trans hOC
  have hYn : ∀ y ∈ Y, |y - y₀| < η := fun y hy => by
    rw [abs_lt]; constructor <;> linarith [(hsub hy).2.1, (hsub hy).2.2]
  -- the two ends of the block, in the coordinates of `U`
  have hmin : min u v ∈ Ioo (β.a + η / 4) (β.a + 3 * η / 4) ∧
      max u v ∈ Ioo (β.b - 3 * η / 4) (β.b - η / 4) := by
    rcases hor with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [abs_lt] at hu hv
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rw [abs_lt] at hu hv
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨⟨hm1, hm2⟩, ⟨hM1, hM2⟩⟩ := hmin
  have hcar : W.carrier = (stage U.k).φ '' (Ioo (min u v) (max u v) ×ˢ Y) := by
    rw [carrier_eq]; exact himg _ subset_rfl
  have hWreg : W.carrier ⊆ β.reg U := by
    rw [hcar]; rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨(x, y), ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hYC hy⟩, rfl⟩
  have hseg : ∀ y ∈ Y, ∀ x ∈ Ioo (min u v) (max u v), (stage U.k).φ (x, y) ∈ W.carrier :=
    fun y hy x hx => by rw [hcar]; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  have hzA : ∀ y ∈ Y, ∀ x ∈ Ioo β.a (β.a + η), (stage U.k).φ (x, y) ∈ A' := fun y hy x hx =>
    hn0 x ⟨hx.1, by linarith [hx.2]⟩ y (hYC hy) (by linarith [hYn y hy])
  have hzB : ∀ y ∈ Y, ∀ x ∈ Ioo (β.b - η) β.b, (stage U.k).φ (x, y) ∈ B' := fun y hy x hx =>
    hn1 x ⟨by linarith [hx.1], hx.2⟩ y (hYC hy) (by linarith [hYn y hy])
  have hnS : ∀ w ∈ A' ∪ B', w ∉ S := fun w hw hwS => by
    rw [← hAB] at hw; exact hw.2 hwS
  -- the left and right ends of the block
  have hL : ∀ y ∈ Y, (stage U.k).φ (min u v, y) ∈ A' ∧
      (stage U.k).φ (min u v, y) ∈ closure (W.carrier ∩ A') := fun y hy =>
    ⟨hzA y hy _ ⟨by linarith, by linarith⟩,
      mem_closure_of_seg (s := min u v + η / 4) (by linarith)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (hβ.y_mem (hYC hy))
        fun x hx => ⟨hseg y hy x ⟨hx.1, by linarith [hx.2]⟩,
          hzA y hy x ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩⟩
  have hR : ∀ y ∈ Y, (stage U.k).φ (max u v, y) ∈ B' ∧
      (stage U.k).φ (max u v, y) ∈ closure (W.carrier ∩ B') := fun y hy =>
    ⟨hzB y hy _ ⟨by linarith, by linarith⟩,
      mem_closure_of_seg' (s := max u v - η / 4) (by linarith)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (hβ.y_mem (hYC hy))
        fun x hx => ⟨hseg y hy x ⟨by linarith [hx.1], hx.2⟩,
          hzB y hy x ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩⟩
  have he0 : W.end₀ = (stage U.k).φ '' ({u} ×ˢ Y) := by
    rw [end₀_eq]; ext z; constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      rw [mem_singleton_iff] at hx; subst hx
      exact ⟨(u, g t), ⟨mem_singleton _, t, ht, rfl⟩, ((hend t ht).1).symm⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, t, ht, rfl⟩, rfl⟩
      rw [mem_singleton_iff] at hx; subst hx
      exact ⟨((W.i : ℝ), t), ⟨mem_singleton _, ht⟩, (hend t ht).1⟩
  have he1 : W.end₁ = (stage U.k).φ '' ({v} ×ˢ Y) := by
    rw [end₁_eq]; ext z; constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      rw [mem_singleton_iff] at hx; subst hx
      exact ⟨(v, g t), ⟨mem_singleton _, t, ht, rfl⟩, ((hend t ht).2).symm⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, t, ht, rfl⟩, rfl⟩
      rw [mem_singleton_iff] at hx; subst hx
      exact ⟨((W.j : ℝ) + 1, t), ⟨mem_singleton _, ht⟩, (hend t ht).2⟩
  have hSP : Disjoint S (A' ∪ B') := Set.disjoint_left.2 fun w hwS hw => hnS w hw hwS
  have hcov : W.carrier \ S ⊆ A' ∪ B' := fun w hw => by rw [← hAB]; exact ⟨hWreg hw.1, hw.2⟩
  have hWG : W ∈ Q.G S := by
    rcases le_total u v with huv | huv
    · rw [min_eq_left huv] at hL; rw [max_eq_right huv] at hR
      refine mem_G_of_parts hA hB hd hSP hcov ?_ ?_ ?_
      · rw [Section.ends, he0, he1]
        refine Set.disjoint_left.2 fun w hwS hw => ?_
        rcases hw with ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ | ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ <;>
          rw [mem_singleton_iff] at hx <;> subst hx
        · exact hnS _ (Or.inl (hL y hy).1) hwS
        · exact hnS _ (Or.inr (hR y hy).1) hwS
      · rw [he0]; rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        rw [mem_singleton_iff] at hx; subst hx; exact (hL y hy).2
      · rw [he1]; rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        rw [mem_singleton_iff] at hx; subst hx; exact (hR y hy).2
    · rw [min_eq_right huv] at hL; rw [max_eq_left huv] at hR
      refine mem_G_of_parts hB hA hd.symm (by rwa [union_comm])
        (by rw [union_comm]; exact hcov) ?_ ?_ ?_
      · rw [Section.ends, he0, he1]
        refine Set.disjoint_left.2 fun w hwS hw => ?_
        rcases hw with ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ | ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ <;>
          rw [mem_singleton_iff] at hx <;> subst hx
        · exact hnS _ (Or.inr (hR y hy).1) hwS
        · exact hnS _ (Or.inl (hL y hy).1) hwS
      · rw [he0]; rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        rw [mem_singleton_iff] at hx; subst hx; exact (hR y hy).2
      · rw [he1]; rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        rw [mem_singleton_iff] at hx; subst hx; exact (hL y hy).2
  obtain ⟨w, hwW, hwB⟩ := hlam W hWG
  rw [hcar] at hwW
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hwW
  exact ⟨x, y, ⟨by linarith [hx.1], by linarith [hx.2]⟩, hYO hy, hwB⟩

/-- A box is in `G(S)` if it is a part of a section `X ∈ G(S)` cut out by an open set
containing its ends, and its ends lie in the ends of `X`. -/
theorem GB_of_part {S : Set E} {X : Section Q} (hXG : X ∈ Q.G S) {Z : Box} {O : Set E}
    (hO : IsOpen O) (hreg : Z.reg U = X.carrier ∩ O) (he : Z.e0 U ∪ Z.e1 U ⊆ O)
    (hor : (Z.e0 U ⊆ X.end₀ ∧ Z.e1 U ⊆ X.end₁) ∨ (Z.e0 U ⊆ X.end₁ ∧ Z.e1 U ⊆ X.end₀)) :
    GB U S Z := by
  obtain ⟨hSX, AX, BX, hXAB, hd, ⟨OA, hOA, hA⟩, ⟨OB, hOB, hB⟩, h0, h1⟩ := hXG
  have hends : Z.e0 U ∪ Z.e1 U ⊆ X.ends := by
    rcases hor with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
    · exact union_subset_union h0' h1'
    · rw [Section.ends, union_comm]; exact union_subset_union h1' h0'
  refine ⟨hSX.mono_right hends, ?_⟩
  have hsplit : Z.reg U \ S = AX ∩ O ∪ BX ∩ O := by
    rw [hreg, ← union_inter_distrib_right, ← hXAB]
    ext w; simp only [mem_sdiff, mem_inter_iff]; tauto
  have hAo : ∃ O', IsOpen O' ∧ AX ∩ O = Q.I ∩ O' :=
    ⟨OA ∩ O, hOA.inter hO, by rw [hA]; ext; simp only [mem_inter_iff]; tauto⟩
  have hBo : ∃ O', IsOpen O' ∧ BX ∩ O = Q.I ∩ O' :=
    ⟨OB ∩ O, hOB.inter hO, by rw [hB]; ext; simp only [mem_inter_iff]; tauto⟩
  have hcl : ∀ {Y Y' : Set E}, Y ⊆ O → Y ⊆ Y' → Y' ⊆ closure AX → Y ⊆ closure (AX ∩ O) :=
    fun hYO hYY hY' z hz => mem_closure_inter_open (hY' (hYY hz)) hO (hYO hz)
  have hcl' : ∀ {Y Y' : Set E}, Y ⊆ O → Y ⊆ Y' → Y' ⊆ closure BX → Y ⊆ closure (BX ∩ O) :=
    fun hYO hYY hY' z hz => mem_closure_inter_open (hY' (hYY hz)) hO (hYO hz)
  have he0 : Z.e0 U ⊆ O := subset_union_left.trans he
  have he1 : Z.e1 U ⊆ O := subset_union_right.trans he
  rcases hor with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
  · exact ⟨AX ∩ O, BX ∩ O, hsplit, hd.mono inter_subset_left inter_subset_left, hAo, hBo,
      hcl he0 h0' h0, hcl' he1 h1' h1⟩
  · exact ⟨BX ∩ O, AX ∩ O, by rw [hsplit, union_comm],
      hd.symm.mono inter_subset_left inter_subset_left, hBo, hAo, hcl' he0 h0' h1,
      hcl he1 h1' h0⟩

end tools

/-- **Property λ** for boxes: the box is in `G(S)` for a separating set `S` missing `A` such
that every section in `G(S)` meets `B`. -/
def Lam (A B : Set E) (U : Section Q) (β : Box) : Prop :=
  ∃ S, IsSeparator Q.I S ∧ Disjoint S A ∧ GB U S β ∧ ∀ W ∈ Q.G S, (W.carrier ∩ B).Nonempty

section pbox

variable {U : Section Q}

/-- **Small boxes with property λ** next to a point of `B` (Rudin's `P(U)`): hypothesis (2) of
Lemma 3, applied to a small block of `U` around the point. -/
theorem exists_pbox {A B : Set E}
    (h2 : ∀ W : Section Q, (W.carrier ∩ B).Nonempty → ∃ (X : Section Q) (S : Set E),
      X.IsStrip W ∧ IsSeparator Q.I S ∧ Disjoint S A ∧ X ∈ Q.G S ∧
      ∀ U ∈ Q.G S, (U.carrier ∩ B).Nonempty)
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Ioo (U.i : ℝ) (U.j + 1)) (hy₀ : y₀ ∈ heights U)
    (hp : (stage U.k).φ (x₀, y₀) ∈ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Z : Box, Z.Ok U ∧ Lam A B U Z ∧ IsClosed Z.C ∧ Z.C.Nonempty ∧
      Z.C ⊆ Ioo (y₀ - δ) (y₀ + δ) ∧ Z.a ∈ Ioo (x₀ - δ) x₀ ∧ Z.b ∈ Ioo x₀ (x₀ + δ) := by
  obtain ⟨hx1, hx2⟩ := hx₀
  set δ' := min (δ / 2) (min (x₀ - U.i) (U.j + 1 - x₀) / 2) with hδ'def
  have hδ' : 0 < δ' := lt_min (by linarith) (by
    have := lt_min (show 0 < x₀ - U.i by linarith) (show 0 < U.j + 1 - x₀ by linarith)
    linarith)
  have hδ'1 : δ' ≤ δ / 2 := min_le_left _ _
  have hδ'2 : δ' ≤ (x₀ - U.i) / 2 := (min_le_right _ _).trans (by
    have := min_le_left (x₀ - U.i) (U.j + 1 - x₀); linarith)
  have hδ'3 : δ' ≤ (U.j + 1 - x₀) / 2 := (min_le_right _ _).trans (by
    have := min_le_right (x₀ - U.i) (U.j + 1 - x₀); linarith)
  obtain ⟨W, u, v, g, hor, hg, hy, hsub, himg, hend⟩ := exists_block U hy₀
    (x₁ := x₀ - δ') (x₂ := x₀ + δ') (by linarith) (by linarith) (by linarith)
    (show 0 < δ' / 2 by linarith)
  have hmin : min u v ∈ Ioo (x₀ - 3 * δ' / 2) (x₀ - δ' / 2) ∧
      max u v ∈ Ioo (x₀ + δ' / 2) (x₀ + 3 * δ' / 2) := by
    rcases hor with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [abs_lt] at hu hv
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rw [abs_lt] at hu hv
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨⟨hm1, hm2⟩, ⟨hM1, hM2⟩⟩ := hmin
  obtain ⟨wi1, wij, wL⟩ := Section.bounds W
  have hinjW := (stage W.k).emb.inj
  have hrectW : ∀ {s t : Set ℝ}, s ⊆ Icc (W.i : ℝ) (W.j + 1) → t ⊆ Icc 0 1 →
      s ×ˢ t ⊆ rect (stage W.k).L := fun hs ht => box_subset_rect W hs ht
  -- the point lies in the block
  have hpW : (stage U.k).φ (x₀, y₀) ∈ W.carrier := by
    rw [carrier_eq, himg _ subset_rfl]
    exact ⟨(x₀, y₀), ⟨⟨by linarith, by linarith⟩, hy⟩, rfl⟩
  obtain ⟨X, S', hXs, hS', hS'A, hXG, hlam⟩ := h2 W ⟨_, hpW, hp⟩
  obtain ⟨K, hKc, hKH, hXK⟩ := strip_heights hXs
  have hKcpt : IsCompact K := (isCompact_heights W).of_isClosed_subset hKc hKH
  set xm := ((W.i : ℝ) + (W.j + 1)) / 2 with hxm
  have hxmW : xm ∈ Ioo (W.i : ℝ) (W.j + 1) := ⟨by linarith, by linarith⟩
  have hmemX : ∀ t ∈ K, (stage W.k).φ (xm, t) ∈ X.carrier := fun t ht => by
    rw [hXK]; exact ⟨(xm, t), ⟨hxmW, ht⟩, rfl⟩
  -- the two classes of heights of `X`
  have hcont : ContinuousOn (fun t => (stage W.k).φ ((W.i : ℝ), t)) K :=
    (stage W.k).emb.cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => hrectW (singleton_subset_iff.2 ⟨le_rfl, by linarith⟩)
        (heights_subset_Icc W) ⟨mem_singleton _, hKH ht⟩)
  set Kp := K ∩ (fun t => (stage W.k).φ ((W.i : ℝ), t)) ⁻¹' X.end₀ with hKpdef
  set Km := K ∩ (fun t => (stage W.k).φ ((W.i : ℝ), t)) ⁻¹' X.end₁ with hKmdef
  have hKpc : IsClosed Kp := hcont.preimage_isClosed_of_isClosed hKc (isClosed_end₀ X)
  have hKmc : IsClosed Km := hcont.preimage_isClosed_of_isClosed hKc (isClosed_end₁ X)
  have harc : ∀ t ∈ K,
      ((stage W.k).φ ((W.i : ℝ), t) ∈ X.end₀ ∧ (stage W.k).φ ((W.j : ℝ) + 1, t) ∈ X.end₁) ∨
      ((stage W.k).φ ((W.i : ℝ), t) ∈ X.end₁ ∧ (stage W.k).φ ((W.j : ℝ) + 1, t) ∈ X.end₀) :=
    fun t ht => (strip_arc_of_mem hXs (hKH ht) hxmW (hmemX t ht)).2
  have hdisj := disjoint_end₀_end₁ X
  -- a nonempty class, closed and open in `K`, with its orientation
  have hKne : K.Nonempty := by
    obtain ⟨y, hy⟩ := heights_nonempty X
    obtain ⟨xi1, xij, -⟩ := Section.bounds X
    have : (stage X.k).φ (((X.i : ℝ) + (X.j + 1)) / 2, y) ∈ X.carrier := by
      rw [carrier_eq]; exact ⟨_, ⟨⟨by linarith, by linarith⟩, hy⟩, rfl⟩
    rw [hXK] at this
    obtain ⟨⟨_, t⟩, ⟨-, ht⟩, -⟩ := this
    exact ⟨t, ht⟩
  obtain ⟨Kc, hKcK, hKcc, hKcne, ⟨OK, hOK, hKcO⟩, hKor⟩ : ∃ Kc ⊆ K, IsClosed Kc ∧ Kc.Nonempty ∧
      (∃ O : Set ℝ, IsOpen O ∧ Kc = K ∩ O) ∧
      ((∀ t ∈ Kc, (stage W.k).φ ((W.i : ℝ), t) ∈ X.end₀ ∧
          (stage W.k).φ ((W.j : ℝ) + 1, t) ∈ X.end₁) ∨
        (∀ t ∈ Kc, (stage W.k).φ ((W.i : ℝ), t) ∈ X.end₁ ∧
          (stage W.k).φ ((W.j : ℝ) + 1, t) ∈ X.end₀)) := by
    have hcov : ∀ t ∈ K, t ∈ Kp ∨ t ∈ Km := fun t ht => by
      rcases harc t ht with h | h
      exacts [Or.inl ⟨ht, h.1⟩, Or.inr ⟨ht, h.1⟩]
    have hpm : ∀ t, t ∈ Kp → t ∉ Km := fun t h1 h2 =>
      Set.disjoint_left.1 hdisj h1.2 h2.2
    by_cases hp : Kp.Nonempty
    · refine ⟨Kp, inter_subset_left, hKpc, hp, ⟨Kmᶜ, hKmc.isOpen_compl, ?_⟩, Or.inl ?_⟩
      · ext t; constructor
        · intro h; exact ⟨h.1, hpm t h⟩
        · rintro ⟨ht, htm⟩; exact (hcov t ht).resolve_right htm
      · intro t ht
        rcases harc t ht.1 with h | h
        · exact h
        · exact absurd h.1 (Set.disjoint_left.1 hdisj ht.2)
    · have hm : Km.Nonempty := by
        obtain ⟨t, ht⟩ := hKne
        exact ⟨t, (hcov t ht).resolve_left fun h => hp ⟨t, h⟩⟩
      refine ⟨Km, inter_subset_left, hKmc, hm, ⟨Kpᶜ, hKpc.isOpen_compl, ?_⟩, Or.inr ?_⟩
      · ext t; constructor
        · intro h; exact ⟨h.1, fun h' => hpm t h' h⟩
        · rintro ⟨ht, htp⟩; exact (hcov t ht).resolve_left htp
      · intro t ht
        rcases harc t ht.1 with h | h
        · exact absurd ht.2 (Set.disjoint_left.1 hdisj h.1)
        · exact h
  -- the box
  set Z : Box := ⟨min u v, max u v, g '' Kc⟩ with hZdef
  have hKcH : Kc ⊆ heights W := hKcK.trans hKH
  have hZC : g '' Kc ⊆ heights U ∩ Ioo (y₀ - δ' / 2) (y₀ + δ' / 2) :=
    (image_mono hKcH).trans hsub
  -- the window of `W` over `OK`
  set win := (stage W.k).φ '' (Ioo ((W.i : ℝ) - 1 / 2) (W.j + 3 / 2) ×ˢ (OK ∩ Ioo 0 1))
    with hwindef
  have hwin : IsOpen win := isOpen_window W (by linarith) (by linarith) hOK
  have hKO : ∀ t ∈ Kc, t ∈ OK ∩ Ioo 0 1 := fun t ht => by
    rw [hKcO] at ht; exact ⟨ht.2, heights_subset_Ioo W (hKH ht.1)⟩
  have hregW : (stage W.k).φ '' (Ioo (W.i : ℝ) (W.j + 1) ×ˢ Kc) = X.carrier ∩ win := by
    rw [hXK, hwindef, ← hinjW.image_inter (hrectW Ioo_subset_Icc_self (hKH.trans
      (heights_subset_Icc W))) (fun p hp => win_rect W (by linarith) (by linarith) hp.1 hp.2.2)]
    congr 1
    ext ⟨x, t⟩
    simp only [mem_prod, mem_inter_iff, mem_Ioo]
    constructor
    · rintro ⟨hx, ht⟩
      exact ⟨⟨hx, hKcK ht⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩, hKO t ht⟩
    · rintro ⟨⟨hx, ht⟩, -, hto, -⟩
      exact ⟨hx, by rw [hKcO]; exact ⟨ht, hto⟩⟩
  have hreg : Z.reg U = X.carrier ∩ win := by
    rw [← hregW, himg _ hKcH]; rfl
  have hZok : Z.Ok U := by
    refine ⟨by linarith, by linarith, by linarith, relOpen_of_region (fun y hy => (hZC hy).1)
      (x₁ := min u v) (x₂ := max u v) (by linarith) (by linarith) (by linarith)
      (O := interior X.links ∩ win) (isOpen_interior.inter hwin) ?_⟩
    rw [← inter_assoc]; exact hreg.symm
  -- the ends of the box
  have hEi : (stage U.k).φ '' ({u} ×ˢ (g '' Kc)) =
      (stage W.k).φ '' ({(W.i : ℝ)} ×ˢ Kc) := by
    ext z; constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, t, ht, rfl⟩, rfl⟩
      rw [mem_singleton_iff] at hx; subst hx
      exact ⟨((W.i : ℝ), t), ⟨mem_singleton _, ht⟩, (hend t (hKcH ht)).1⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      rw [mem_singleton_iff] at hx; subst hx
      exact ⟨(u, g t), ⟨mem_singleton _, t, ht, rfl⟩, ((hend t (hKcH ht)).1).symm⟩
  have hEj : (stage U.k).φ '' ({v} ×ˢ (g '' Kc)) =
      (stage W.k).φ '' ({(W.j : ℝ) + 1} ×ˢ Kc) := by
    ext z; constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, t, ht, rfl⟩, rfl⟩
      rw [mem_singleton_iff] at hx; subst hx
      exact ⟨((W.j : ℝ) + 1, t), ⟨mem_singleton _, ht⟩, (hend t (hKcH ht)).2⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      rw [mem_singleton_iff] at hx; subst hx
      exact ⟨(v, g t), ⟨mem_singleton _, t, ht, rfl⟩, ((hend t (hKcH ht)).2).symm⟩
  have hEiw : (stage W.k).φ '' ({(W.i : ℝ)} ×ˢ Kc) ⊆ win := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    rw [mem_singleton_iff] at hx; subst hx
    exact ⟨((W.i : ℝ), t), ⟨⟨by linarith, by linarith⟩, hKO t ht⟩, rfl⟩
  have hEjw : (stage W.k).φ '' ({(W.j : ℝ) + 1} ×ˢ Kc) ⊆ win := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    rw [mem_singleton_iff] at hx; subst hx
    exact ⟨((W.j : ℝ) + 1, t), ⟨⟨by linarith, by linarith⟩, hKO t ht⟩, rfl⟩
  have hor' : ((stage W.k).φ '' ({(W.i : ℝ)} ×ˢ Kc) ⊆ X.end₀ ∧
        (stage W.k).φ '' ({(W.j : ℝ) + 1} ×ˢ Kc) ⊆ X.end₁) ∨
      ((stage W.k).φ '' ({(W.i : ℝ)} ×ˢ Kc) ⊆ X.end₁ ∧
        (stage W.k).φ '' ({(W.j : ℝ) + 1} ×ˢ Kc) ⊆ X.end₀) := by
    rcases hKor with h | h
    · left; constructor
      · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; rw [mem_singleton_iff] at hx; subst hx; exact (h t ht).1
      · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; rw [mem_singleton_iff] at hx; subst hx; exact (h t ht).2
    · right; constructor
      · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; rw [mem_singleton_iff] at hx; subst hx; exact (h t ht).1
      · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; rw [mem_singleton_iff] at hx; subst hx; exact (h t ht).2
  have hGB : GB U S' Z := by
    rcases le_total u v with huv | huv
    · have h0 : Z.e0 U = (stage W.k).φ '' ({(W.i : ℝ)} ×ˢ Kc) := by
        rw [← hEi]; show (stage U.k).φ '' ({min u v} ×ˢ _) = _; rw [min_eq_left huv]
      have h1 : Z.e1 U = (stage W.k).φ '' ({(W.j : ℝ) + 1} ×ˢ Kc) := by
        rw [← hEj]; show (stage U.k).φ '' ({max u v} ×ˢ _) = _; rw [max_eq_right huv]
      refine GB_of_part hXG hwin hreg (by rw [h0, h1]; exact union_subset hEiw hEjw) ?_
      rw [h0, h1]; exact hor'
    · have h0 : Z.e0 U = (stage W.k).φ '' ({(W.j : ℝ) + 1} ×ˢ Kc) := by
        rw [← hEj]; show (stage U.k).φ '' ({min u v} ×ˢ _) = _; rw [min_eq_right huv]
      have h1 : Z.e1 U = (stage W.k).φ '' ({(W.i : ℝ)} ×ˢ Kc) := by
        rw [← hEi]; show (stage U.k).φ '' ({max u v} ×ˢ _) = _; rw [max_eq_left huv]
      refine GB_of_part hXG hwin hreg (by rw [h0, h1]; exact union_subset hEjw hEiw) ?_
      rw [h0, h1]; rcases hor' with h | h
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl ⟨h.2, h.1⟩
  refine ⟨Z, hZok, ⟨S', hS', hS'A, hGB, hlam⟩,
    ((hKcpt.of_isClosed_subset hKcc hKcK).image_of_continuousOn hg.continuousOn).isClosed,
    hKcne.image g, fun y hy => ⟨by linarith [(hZC hy).2.1], by linarith [(hZC hy).2.2]⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end pbox

end Plane

end

end Erdos910.Rudin
