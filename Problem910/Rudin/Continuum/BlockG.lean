import Rudin.Continuum.Strips

/-!
# 1.5 (c), second part: if `U ∈ G(S)` is a block of `V`, then `V ∈ G(S ∩ U)`

Let `U \ S = A ∪ B` split `U`. Since `S` is closed and misses the ends of `U`, the parts of `U`
within `ε` of its two ends miss `S`. There every horizontal segment lies in `A` or in `B`, and
since the left end of `U` lies in the closure of `A`, the segments near it all lie in `A`
(`side_subset`); similarly the segments near the right end lie in `B`. Then
`A' = A ∪ (V left of i + ε)` and `B' = B ∪ (V right of j + 1 - ε)` split `V \ (S ∩ U)`.
-/

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

/-- Near an end of `U` that lies in the closure of `A`, the points of `U` lie in `A`. -/
theorem side_subset {U : Section Q} {S A B OA OB : Set E} (hA : A = Q.I ∩ OA) (hB : B = Q.I ∩ OB)
    (hOA : IsOpen OA) (hOB : IsOpen OB) (hdisj : Disjoint A B) (hAB : U.carrier \ S = A ∪ B)
    {e ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (he : e = U.i ∨ e = U.j + 1)
    (hnoS : ∀ x ∈ Ioo (U.i : ℝ) (U.j + 1) ∩ Ioo (e - ε) (e + ε), ∀ y ∈ heights U,
      (stage U.k).φ (x, y) ∉ S)
    (hcl : ∀ y ∈ heights U, (stage U.k).φ (e, y) ∈ closure A) :
    ∀ x ∈ Ioo (U.i : ℝ) (U.j + 1) ∩ Ioo (e - ε) (e + ε), ∀ y ∈ heights U,
      (stage U.k).φ (x, y) ∈ A := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  set J := Ioo (U.i : ℝ) (U.j + 1) ∩ Ioo (e - ε) (e + ε)
  have hinj := (stage U.k).emb.inj
  have hAU : A ⊆ U.carrier := fun w hw => by
    have : w ∈ U.carrier \ S := by rw [hAB]; exact Or.inl hw
    exact this.1
  have hABI : ∀ w ∈ A ∪ B, w ∈ Q.I := by
    rintro w (h | h)
    · rw [hA] at h; exact h.1
    · rw [hB] at h; exact h.1
  have hseg : ∀ y ∈ heights U, (stage U.k).φ '' (J ×ˢ {y}) ⊆ A ∨
      (stage U.k).φ '' (J ×ˢ {y}) ⊆ B := by
    intro y hy
    have hpc : IsPreconnected ((stage U.k).φ '' (J ×ˢ {y})) := by
      refine IsPreconnected.image ?_ _ ((stage U.k).emb.cont.mono
        (box_subset_rect U (inter_subset_left.trans Ioo_subset_Icc_self)
          (singleton_subset_iff.2 (heights_subset_Icc U hy))))
      refine IsPreconnected.prod ?_ isPreconnected_singleton
      have hJ : J = Ioo (max (U.i : ℝ) (e - ε)) (min ((U.j : ℝ) + 1) (e + ε)) := Ioo_inter_Ioo
      rw [hJ]; exact isPreconnected_Ioo
    have hsub : (stage U.k).φ '' (J ×ˢ {y}) ⊆ A ∪ B := by
      rintro _ ⟨⟨x, y'⟩, ⟨hx, rfl⟩, rfl⟩
      rw [← hAB, carrier_eq]
      exact ⟨⟨(x, y'), ⟨hx.1, hy⟩, rfl⟩, hnoS x hx y' hy⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 hpc OA OB hOA hOB
      (fun w hw => by
        rcases hsub hw with h | h
        · rw [hA] at h; exact Or.inl h.2
        · rw [hB] at h; exact Or.inr h.2)
      (by
        ext w
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hw hwA hwB
        have hwI : w ∈ Q.I := hABI w (hsub hw)
        exact Set.disjoint_left.1 hdisj (by rw [hA]; exact ⟨hwI, hwA⟩)
          (by rw [hB]; exact ⟨hwI, hwB⟩)) with h | h
    · left; intro w hw
      have hwI : w ∈ Q.I := hABI w (hsub hw)
      rw [hA]; exact ⟨hwI, h hw⟩
    · right; intro w hw
      have hwI : w ∈ Q.I := hABI w (hsub hw)
      rw [hB]; exact ⟨hwI, h hw⟩
  intro x hx y hy
  by_contra hxA
  have hy01 := heights_subset_Icc U hy
  have hmemseg : ∀ x' ∈ J, ∀ y' ∈ heights U,
      (stage U.k).φ (x', y') ∈ (stage U.k).φ '' (J ×ˢ {y'}) := fun x' hx' y' _ =>
    ⟨(x', y'), ⟨hx', mem_singleton _⟩, rfl⟩
  have hsegB : (stage U.k).φ '' (J ×ˢ {y}) ⊆ B :=
    (hseg y hy).resolve_left fun h => hxA (h (hmemseg x hx y hy))
  -- nearby heights also have their segment in `B`
  have hxB : (stage U.k).φ (x, y) ∈ OB := by
    have := hsegB (hmemseg x hx y hy); rw [hB] at this; exact this.2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hOB _ hxB
  have hxr : (x, y) ∈ rect (stage U.k).L :=
    box_subset_rect U (inter_subset_left.trans Ioo_subset_Icc_self)
      (singleton_subset_iff.2 hy01) (show (x, y) ∈ _ from ⟨hx, rfl⟩)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.1 (stage U.k).emb.cont _ hxr r hr
  have hnear : ∀ t ∈ heights U, |t - y| < δ → (stage U.k).φ '' (J ×ˢ {t}) ⊆ B := by
    intro t ht hty
    refine (hseg t ht).resolve_left fun h => ?_
    have h1 := h (hmemseg x hx t ht)
    have h2 : (stage U.k).φ (x, t) ∈ OB := by
      apply hball
      rw [mem_ball]
      apply hcont _ (box_subset_rect U (inter_subset_left.trans Ioo_subset_Icc_self)
        (singleton_subset_iff.2 (heights_subset_Icc U ht)) (show (x, t) ∈ _ from ⟨hx, rfl⟩))
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hδ hty
    have hI : (stage U.k).φ (x, t) ∈ Q.I := (hAU h1).1
    exact Set.disjoint_left.1 hdisj h1 (by rw [hB]; exact ⟨hI, h2⟩)
  -- a neighbourhood of the end point
  set T := Ioo (y - δ) (y + δ) ∩ Ioo 0 1
  have he1 : (U.i : ℝ) ≤ e ∧ e ≤ U.j + 1 := by
    rcases he with rfl | rfl
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
  have hGsub : Ioo (e - ε) (e + ε) ×ˢ T ⊆ orect (stage U.k).L := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2.2⟩
  have hGo := (stage U.k).emb.isOpen _ hGsub (isOpen_Ioo.prod (isOpen_Ioo.inter isOpen_Ioo))
  have hzG : (stage U.k).φ (e, y) ∈ (stage U.k).φ '' (Ioo (e - ε) (e + ε) ×ˢ T) :=
    ⟨(e, y), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      heights_subset_Ioo U hy⟩, rfl⟩
  obtain ⟨w, hwG, hwA⟩ := (_root_.mem_closure_iff.1 (hcl y hy)) _ hGo hzG
  have hwU := hAU hwA
  rw [carrier_eq] at hwU
  obtain ⟨⟨x₁, t₁⟩, ⟨hx₁, ht₁⟩, rfl⟩ := hwU
  obtain ⟨⟨x₂, t₂⟩, hp₂, he₂⟩ := hwG
  have := hinj (orect_subset_rect _ (hGsub hp₂))
    (box_subset_rect U Ioo_subset_Icc_self (heights_subset_Icc U) ⟨hx₁, ht₁⟩) he₂
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  have hB' := hnear t₂ ht₁ (by rw [abs_lt]; exact ⟨by linarith [hp₂.2.1.1], by linarith [hp₂.2.1.2]⟩)
    (hmemseg x₂ ⟨hx₁, hp₂.1⟩ t₂ ht₁)
  exact Set.disjoint_left.1 hdisj hwA hB'

/-- **1.5 (c), second part.** If `U ∈ G(S)` is a block of `V`, then `V ∈ G(S ∩ U)`. -/
theorem mem_G_of_isBlock {S : Set E} (hS : IsSeparator Q.I S) {U V : Section Q}
    (hU : U ∈ Q.G S) (hUV : U.IsBlock V) : V ∈ Q.G (S ∩ U.carrier) := by
  have hSc : IsClosed S := hS.1
  obtain ⟨hk, hVi, hUj⟩ := hUV
  obtain ⟨hSU, A, B, hAB, hdisj, ⟨OA, hOA, hA⟩, ⟨OB, hOB, hB⟩, h0, h1⟩ := hU
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  obtain ⟨vi1, vij, vL⟩ := Section.bounds V
  have hVi' : (V.i : ℝ) ≤ U.i := by exact_mod_cast hVi
  have hUj' : (U.j : ℝ) ≤ V.j := by exact_mod_cast hUj
  have hinj := (stage V.k).emb.inj
  have hφ : (stage U.k).φ = (stage V.k).φ := by rw [hk]
  have hLk : (stage U.k).L = (stage V.k).L := by rw [hk]
  have hH : heights U = heights V := by
    ext y
    show ((U.i : ℝ), y) ∈ Islice _ (U.k + 1) ↔ _
    rw [hk]
    exact mem_Islice_iff V ⟨hVi', by linarith⟩
  have hcU : U.carrier = (stage V.k).φ '' (Ioo (U.i : ℝ) (U.j + 1) ×ˢ heights V) := by
    rw [carrier_eq, hφ, hH]
  have hAU : A ⊆ U.carrier \ S := fun w hw => by rw [hAB]; exact Or.inl hw
  have hBU : B ⊆ U.carrier \ S := fun w hw => by rw [hAB]; exact Or.inr hw
  have hUV : U.carrier ⊆ V.carrier := by
    rw [hcU, carrier_eq]
    exact image_mono (prod_mono (Ioo_subset_Ioo hVi' (by linarith)) subset_rfl)
  have hboxV : ∀ {s t : Set ℝ}, s ⊆ Icc (V.i : ℝ) (V.j + 1) → t ⊆ Icc 0 1 →
      s ×ˢ t ⊆ rect (stage V.k).L := fun hs ht => box_subset_rect V hs ht
  have hUI : Icc (U.i : ℝ) (U.j + 1) ⊆ Icc (V.i : ℝ) (V.j + 1) :=
    Icc_subset_Icc hVi' (by linarith)
  -- `S` stays away from the ends of `U`
  set K := (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights V) ∩ (stage V.k).φ ⁻¹' S
  have hKc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_heights V)).of_isClosed_subset
      (((stage V.k).emb.cont.mono (hboxV hUI (heights_subset_Icc V))).preimage_isClosed_of_isClosed
        (isCompact_Icc.prod (isCompact_heights V)).isClosed hSc) inter_subset_left
  have hKend : ∀ p ∈ K, (U.i : ℝ) < p.1 ∧ p.1 < U.j + 1 := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hS'⟩
    refine ⟨lt_of_le_of_ne hx.1 fun h => ?_, lt_of_le_of_ne hx.2 fun h => ?_⟩
    · subst h
      have : (stage V.k).φ ((U.i : ℝ), y) ∈ U.end₀ := by
        rw [end₀_eq, hφ, hH]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩
      exact Set.disjoint_left.1 hSU hS' (Or.inl this)
    · subst h
      have : (stage V.k).φ ((U.j : ℝ) + 1, y) ∈ U.end₁ := by
        rw [end₁_eq, hφ, hH]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩
      exact Set.disjoint_left.1 hSU hS' (Or.inr this)
  obtain ⟨ε, hε, hε2, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ p ∈ K, (U.i : ℝ) + ε ≤ p.1 ∧ p.1 ≤ U.j + 1 - ε := by
    by_cases hK : K.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := hKc.exists_isMinOn hK
        (f := fun p : ℝ × ℝ => min (p.1 - U.i) (U.j + 1 - p.1)) (by fun_prop)
      have hpos : 0 < min (p₀.1 - U.i) (U.j + 1 - p₀.1) := by
        have := hKend p₀ hp₀; exact lt_min (by linarith) (by linarith)
      refine ⟨min (min (p₀.1 - U.i) (U.j + 1 - p₀.1)) (1 / 2), lt_min hpos (by norm_num),
        min_le_right _ _, fun p hp => ?_⟩
      have h1 := hmin hp
      simp only [mem_ofPred_eq] at h1
      have h2 : min (min (p₀.1 - U.i) (U.j + 1 - p₀.1)) (1 / 2) ≤ min (p.1 - U.i) (U.j + 1 - p.1) :=
        (min_le_left _ _).trans h1
      exact ⟨by linarith [h2.trans (min_le_left _ _)], by linarith [h2.trans (min_le_right _ _)]⟩
    · exact ⟨1 / 2, by norm_num, le_rfl, fun p hp => absurd ⟨p, hp⟩ hK⟩
  have hnoS : ∀ x ∈ Ioo (U.i : ℝ) (U.j + 1), (x < U.i + ε ∨ U.j + 1 - ε < x) →
      ∀ y ∈ heights V, (stage V.k).φ (x, y) ∉ S := by
    intro x hx hxe y hy hS'
    have := hεK (x, y) ⟨⟨Ioo_subset_Icc_self hx, hy⟩, hS'⟩
    rcases hxe with h | h
    · linarith [this.1]
    · linarith [this.2]
  -- the two sides
  have TA := side_subset hA hB hOA hOB hdisj hAB hε hε2 (Or.inl rfl)
    (by
      intro x hx y hy
      rw [hφ]; rw [hH] at hy
      exact hnoS x hx.1 (Or.inl hx.2.2) y hy)
    (by
      intro y hy
      apply h0
      rw [end₀_eq]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩)
  have TB := side_subset hB hA hOB hOA hdisj.symm (by rw [union_comm]; exact hAB) hε hε2
    (Or.inr rfl)
    (by
      intro x hx y hy
      rw [hφ]; rw [hH] at hy
      exact hnoS x hx.1 (Or.inr hx.2.1) y hy)
    (by
      intro y hy
      apply h1
      rw [end₁_eq]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩)
  rw [hφ, hH] at TA TB
  -- the open sets to the left and to the right
  set Gle := (stage V.k).φ '' (Ioo 0 ((U.i : ℝ) + ε) ×ˢ Ioo 0 1)
  set Gri := (stage V.k).φ '' (Ioo ((U.j : ℝ) + 1 - ε) (stage V.k).L ×ˢ Ioo 0 1)
  have hGles : Ioo 0 ((U.i : ℝ) + ε) ×ˢ Ioo (0 : ℝ) 1 ⊆ orect (stage V.k).L := fun p hp =>
    ⟨⟨hp.1.1, by rw [← hLk]; linarith [hp.1.2]⟩, hp.2⟩
  have hGris : Ioo ((U.j : ℝ) + 1 - ε) (stage V.k).L ×ˢ Ioo (0 : ℝ) 1 ⊆ orect (stage V.k).L :=
    fun p hp => ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩
  have hGle : IsOpen Gle := (stage V.k).emb.isOpen _ hGles (isOpen_Ioo.prod isOpen_Ioo)
  have hGri : IsOpen Gri := (stage V.k).emb.isOpen _ hGris (isOpen_Ioo.prod isOpen_Ioo)
  -- coordinates of points of `V` in `Gle`, `Gri`
  have hVGL : ∀ x y, x ∈ Ioo (V.i : ℝ) (V.j + 1) → y ∈ heights V →
      (stage V.k).φ (x, y) ∈ Gle → x < U.i + ε := by
    rintro x y hx hy ⟨⟨x', y'⟩, hp, he⟩
    have := hinj (orect_subset_rect _ (hGles hp))
      (hboxV Ioo_subset_Icc_self (heights_subset_Icc V) ⟨hx, hy⟩) he
    simp only [Prod.mk.injEq] at this
    rw [← this.1]; exact hp.1.2
  have hVGR : ∀ x y, x ∈ Ioo (V.i : ℝ) (V.j + 1) → y ∈ heights V →
      (stage V.k).φ (x, y) ∈ Gri → U.j + 1 - ε < x := by
    rintro x y hx hy ⟨⟨x', y'⟩, hp, he⟩
    have := hinj (orect_subset_rect _ (hGris hp))
      (hboxV Ioo_subset_Icc_self (heights_subset_Icc V) ⟨hx, hy⟩) he
    simp only [Prod.mk.injEq] at this
    rw [← this.1]; exact hp.1.1
  have hUL : U.carrier ∩ Gle ⊆ A := by
    rintro w ⟨hwU, hwG⟩
    rw [hcU] at hwU
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hwU
    exact TA x ⟨hx, by linarith [hx.1], hVGL x y (Ioo_subset_Ioo hVi' (by linarith) hx) hy hwG⟩ y hy
  have hUR : U.carrier ∩ Gri ⊆ B := by
    rintro w ⟨hwU, hwG⟩
    rw [hcU] at hwU
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hwU
    exact TB x ⟨hx, hVGR x y (Ioo_subset_Ioo hVi' (by linarith) hx) hy hwG, by linarith [hx.2]⟩ y hy
  have hclos : ∀ {X G : Set E} {z : E}, z ∈ closure X → IsOpen G → z ∈ G →
      z ∈ closure (X ∩ G) := by
    intro X G z hz hG hzG
    rw [_root_.mem_closure_iff] at hz ⊢
    intro o ho hzo
    obtain ⟨w, ⟨hwo, hwG⟩, hwX⟩ := hz (o ∩ G) (ho.inter hG) ⟨hzo, hzG⟩
    exact ⟨w, hwo, hwX, hwG⟩
  refine ⟨?_, A ∪ (V.carrier ∩ Gle), B ∪ (V.carrier ∩ Gri), ?_, ?_,
    ⟨OA ∪ (interior V.links ∩ Gle), hOA.union (isOpen_interior.inter hGle), ?_⟩,
    ⟨OB ∪ (interior V.links ∩ Gri), hOB.union (isOpen_interior.inter hGri), ?_⟩, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro z ⟨-, hzU⟩ hzE
    exact (ends_subset V hzE).2 (hUV hzU)
  · ext w
    constructor
    · rintro ⟨hwV, hwS⟩
      have hwV' := hwV
      rw [carrier_eq] at hwV'
      obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hwV'
      by_cases hxl : x < U.i + ε
      · exact Or.inl (Or.inr ⟨hwV, ⟨(x, y), ⟨⟨by linarith [hx.1], hxl⟩,
          heights_subset_Ioo V hy⟩, rfl⟩⟩)
      by_cases hxr : U.j + 1 - ε < x
      · exact Or.inr (Or.inr ⟨hwV, ⟨(x, y), ⟨⟨hxr, by linarith [hx.2]⟩,
          heights_subset_Ioo V hy⟩, rfl⟩⟩)
      push Not at hxl hxr
      have hwU : (stage V.k).φ (x, y) ∈ U.carrier := by
        rw [hcU]; exact ⟨(x, y), ⟨⟨by linarith, by linarith⟩, hy⟩, rfl⟩
      have : (stage V.k).φ (x, y) ∈ A ∪ B := by
        rw [← hAB]; exact ⟨hwU, fun h => hwS ⟨h, hwU⟩⟩
      rcases this with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rintro ((h | ⟨hwV, hwG⟩) | (h | ⟨hwV, hwG⟩))
      · exact ⟨hUV (hAU h).1, fun h' => (hAU h).2 h'.1⟩
      · refine ⟨hwV, fun h' => ?_⟩
        exact (hAU (hUL ⟨h'.2, hwG⟩)).2 h'.1
      · exact ⟨hUV (hBU h).1, fun h' => (hBU h).2 h'.1⟩
      · refine ⟨hwV, fun h' => ?_⟩
        exact (hBU (hUR ⟨h'.2, hwG⟩)).2 h'.1
  · rw [Set.disjoint_left]
    rintro w (hwA | ⟨hwV, hwL⟩) (hwB | ⟨hwV', hwR⟩)
    · exact Set.disjoint_left.1 hdisj hwA hwB
    · exact Set.disjoint_left.1 hdisj hwA (hUR ⟨(hAU hwA).1, hwR⟩)
    · exact Set.disjoint_left.1 hdisj (hUL ⟨(hBU hwB).1, hwL⟩) hwB
    · have hwV2 := hwV
      rw [carrier_eq] at hwV2
      obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hwV2
      have h1 := hVGL x y hx hy hwL
      have h2 := hVGR x y hx hy hwR
      linarith
  · ext w
    constructor
    · rintro (h | ⟨hwV, hwG⟩)
      · rw [hA] at h; exact ⟨h.1, Or.inl h.2⟩
      · exact ⟨hwV.1, Or.inr ⟨hwV.2, hwG⟩⟩
    · rintro ⟨hI, h | ⟨hint, hwG⟩⟩
      · left; rw [hA]; exact ⟨hI, h⟩
      · exact Or.inr ⟨⟨hI, hint⟩, hwG⟩
  · ext w
    constructor
    · rintro (h | ⟨hwV, hwG⟩)
      · rw [hB] at h; exact ⟨h.1, Or.inl h.2⟩
      · exact ⟨hwV.1, Or.inr ⟨hwV.2, hwG⟩⟩
    · rintro ⟨hI, h | ⟨hint, hwG⟩⟩
      · left; rw [hB]; exact ⟨hI, h⟩
      · exact Or.inr ⟨⟨hI, hint⟩, hwG⟩
  · intro z hz
    have hz' := hz
    rw [end₀_eq] at hz'
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hz'
    rw [mem_singleton_iff] at hx
    subst hx
    refine closure_mono subset_union_right (hclos (ends_subset_closure V (Or.inl hz)) hGle ?_)
    exact ⟨_, ⟨⟨by linarith, by linarith⟩, heights_subset_Ioo V hy⟩, rfl⟩
  · intro z hz
    have hz' := hz
    rw [end₁_eq] at hz'
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hz'
    rw [mem_singleton_iff] at hx
    subst hx
    refine closure_mono subset_union_right (hclos (ends_subset_closure V (Or.inr hz)) hGri ?_)
    exact ⟨_, ⟨⟨by linarith, by linarith⟩, heights_subset_Ioo V hy⟩, rfl⟩

end Plane

end

end Erdos910.Rudin
