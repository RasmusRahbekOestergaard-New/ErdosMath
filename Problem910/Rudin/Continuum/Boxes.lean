import Rudin.Continuum.DisjointStrips

/-!
# Boxes in a section, for Lemma 3

Fix a section `U`. In the coordinates of the stage of `U`, `U = (i, j + 1) × H`. A *box* is
`(a, b) × C` with `i < a < b < j + 1` and `C ⊆ H` open in `H`. Its two ends are `{a} × C` and
`{b} × C`. `GB S β` is the analogue of `G(S)` for a box `β`: `S` misses the ends, and `β \ S`
splits into two sets, open in `I`, whose closures contain the two ends.

The main result here is `resolve`, the box form of Rudin's `Y(U)`: given a box in `G(S)` and a
point `q ∉ S` in its closure, there is a smaller box in `G(S)` over a neighbourhood of the
height of `q`, whose closure misses `q`.
-/

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section helpers

variable (U : Section Q)

theorem mem_rect_U {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1) :
    (x, y) ∈ rect (stage U.k).L :=
  box_subset_rect U (singleton_subset_iff.2 hx) (singleton_subset_iff.2 hy)
    ⟨mem_singleton _, mem_singleton _⟩

theorem φ_inj_U {x y x' y' : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (U.i : ℝ) (U.j + 1)) (hy' : y' ∈ Icc (0 : ℝ) 1)
    (h : (stage U.k).φ (x, y) = (stage U.k).φ (x', y')) : x = x' ∧ y = y' := by
  have := (stage U.k).emb.inj (mem_rect_U U hx hy) (mem_rect_U U hx' hy') h
  simpa only [Prod.mk.injEq] using this

theorem mem_heights_of_I {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1)
    (h : (stage U.k).φ (x, y) ∈ Q.I) : y ∈ heights U := by
  have hl : (stage U.k).φ (x, y) ∈ U.links := by
    rw [Section.links_eq]; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  have : (stage U.k).φ (x, y) ∈ Q.I ∩ U.links := ⟨h, hl⟩
  rw [I_inter_links] at this
  obtain ⟨⟨x', y'⟩, ⟨hx', hy'⟩, he⟩ := this
  have := φ_inj_U U hx' (heights_subset_Icc U hy') hx hy he
  rw [← this.2]; exact hy'

theorem mem_I_of_heights {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ heights U) :
    (stage U.k).φ (x, y) ∈ Q.I := by
  have : (stage U.k).φ (x, y) ∈ Q.I ∩ U.links := by
    rw [I_inter_links]; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  exact this.1

theorem mem_carrier_of {x y : ℝ} (hx : x ∈ Ioo (U.i : ℝ) (U.j + 1)) (hy : y ∈ heights U) :
    (stage U.k).φ (x, y) ∈ U.carrier := by
  rw [carrier_eq]; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

theorem exists_not_mem_heights {s t : ℝ} (hst : s < t) : ∃ c ∈ Ioo s t, c ∉ heights U := by
  by_contra h
  push Not at h
  have := isTotallyDisconnected_heights U (Ioo s t) h isPreconnected_Ioo
  have hs : (s + (t - s) / 3) ∈ Ioo s t := ⟨by linarith, by linarith⟩
  have ht : (s + 2 * (t - s) / 3) ∈ Ioo s t := ⟨by linarith, by linarith⟩
  have := this hs ht
  linarith

/-- An open subset of the heights of `U` (in the subspace topology). -/
def RelOpen (C : Set ℝ) : Prop :=
  C ⊆ heights U ∧ ∀ y ∈ C, ∃ ε > 0, ∀ y' ∈ heights U, |y' - y| < ε → y' ∈ C

theorem relOpen_heights : RelOpen U (heights U) :=
  ⟨subset_rfl, fun _ _ => ⟨1, one_pos, fun _ h _ => h⟩⟩

variable {U} in
theorem RelOpen.inter_Ioo {C : Set ℝ} (hC : RelOpen U C) (c d : ℝ) :
    RelOpen U (C ∩ Ioo c d) := by
  refine ⟨inter_subset_left.trans hC.1, fun y hy => ?_⟩
  obtain ⟨ε, hε, h⟩ := hC.2 y hy.1
  refine ⟨min ε (min (y - c) (d - y)), lt_min hε (lt_min (by linarith [hy.2.1])
    (by linarith [hy.2.2])), fun y' hy' h' => ⟨h y' hy' (lt_of_lt_of_le h' (min_le_left _ _)), ?_⟩⟩
  have h1 := lt_of_lt_of_le h' (min_le_right _ _)
  rw [abs_lt] at h1
  exact ⟨by linarith [min_le_left (y - c) (d - y), h1.1], by
    linarith [min_le_right (y - c) (d - y), h1.2]⟩

variable {U} in
theorem RelOpen.diff_closed {C K : Set ℝ} (hC : RelOpen U C) (hK : IsClosed K) :
    RelOpen U (C \ K) := by
  refine ⟨sdiff_subset.trans hC.1, fun y hy => ?_⟩
  obtain ⟨ε, hε, h⟩ := hC.2 y hy.1
  obtain ⟨ε', hε', h'⟩ := Metric.isOpen_iff.1 hK.isOpen_compl y hy.2
  refine ⟨min ε ε', lt_min hε hε', fun y' hy' hd => ⟨h y' hy' (lt_of_lt_of_le hd (min_le_left _ _)),
    h' ?_⟩⟩
  rw [mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hd (min_le_right _ _)

variable {U} in
theorem RelOpen.mono_heights {C : Set ℝ} (hC : RelOpen U C) {y : ℝ} (hy : y ∈ C) :
    ∃ ε > 0, heights U ∩ Ioo (y - ε) (y + ε) ⊆ C := by
  obtain ⟨ε, hε, h⟩ := hC.2 y hy
  exact ⟨ε, hε, fun y' hy' => h y' hy'.1 (by rw [abs_lt]; constructor <;> linarith [hy'.2.1, hy'.2.2])⟩

/-- A small neighbourhood of a height which is closed and open in `H`. -/
theorem exists_clopen_nbhd (y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c d, c ∈ Ioo (y - ε) y ∧ d ∈ Ioo y (y + ε) ∧ c ∉ heights U ∧ d ∉ heights U := by
  obtain ⟨c, hc, hcH⟩ := exists_not_mem_heights U (show y - ε < y by linarith)
  obtain ⟨d, hd, hdH⟩ := exists_not_mem_heights U (show y < y + ε by linarith)
  exact ⟨c, d, hc, hd, hcH, hdH⟩

theorem isClosed_heights_inter {c d : ℝ} (hc : c ∉ heights U) (hd : d ∉ heights U) :
    IsClosed (heights U ∩ Ioo c d) := by
  have : heights U ∩ Ioo c d = heights U ∩ Icc c d := by
    ext t
    refine ⟨fun h => ⟨h.1, Ioo_subset_Icc_self h.2⟩, fun h => ⟨h.1, ?_, ?_⟩⟩
    · exact lt_of_le_of_ne h.2.1 fun he => hc (he ▸ h.1)
    · exact lt_of_le_of_ne h.2.2 fun he => hd (he.symm ▸ h.1)
  rw [this]; exact (isCompact_heights U).isClosed.inter isClosed_Icc

/-- Continuity of the chart of `U`, in the form used below. -/
theorem cont_U {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ δ > 0, ∀ x' y', x' ∈ Icc (U.i : ℝ) (U.j + 1) → y' ∈ Icc (0 : ℝ) 1 →
      |x' - x| < δ → |y' - y| < δ →
      dist ((stage U.k).φ (x', y')) ((stage U.k).φ (x, y)) < ρ := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.1 (stage U.k).emb.cont _ (mem_rect_U U hx hy) ρ hρ
  refine ⟨δ, hδ, fun x' y' hx' hy' h1 h2 => h _ (mem_rect_U U hx' hy') ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt h1 h2

/-- An open window in the chart of `U`. -/
theorem isOpen_window {x₁ x₂ : ℝ} (h1 : 0 ≤ x₁) (h2 : x₂ ≤ (stage U.k).L) {O : Set ℝ}
    (hO : IsOpen O) : IsOpen ((stage U.k).φ '' (Ioo x₁ x₂ ×ˢ (O ∩ Ioo 0 1))) :=
  (stage U.k).emb.isOpen _ (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2.2⟩)
    (isOpen_Ioo.prod (hO.inter isOpen_Ioo))

theorem L_ge_U : (U.j : ℝ) + 2 ≤ (stage U.k).L := (Section.bounds U).2.2

theorem win_rect {x₁ x₂ x y : ℝ} (h1 : 0 ≤ x₁) (h2 : x₂ ≤ (stage U.k).L) (hx : x ∈ Ioo x₁ x₂)
    (hy : y ∈ Ioo (0 : ℝ) 1) : (x, y) ∈ rect (stage U.k).L :=
  ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy.1.le, hy.2.le⟩

theorem mem_closure_inter_open {X O : Set E} {z : E} (hz : z ∈ closure X) (hO : IsOpen O)
    (hzO : z ∈ O) : z ∈ closure (X ∩ O) := by
  rw [_root_.mem_closure_iff] at hz ⊢
  intro o ho hzo
  obtain ⟨w, ⟨hwo, hwO⟩, hwX⟩ := hz (o ∩ O) (ho.inter hO) ⟨hzo, hzO⟩
  exact ⟨w, hwo, hwX, hwO⟩

theorem exists_far_finite {F : Set ℝ} (hF : F.Finite) {y : ℝ} (hy : y ∉ F) :
    ∃ ε > 0, ∀ t, |t - y| < ε → t ∉ F := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hF.isClosed.isOpen_compl y hy
  exact ⟨ε, hε, fun t ht => h (by rw [mem_ball, Real.dist_eq]; exact ht)⟩

end helpers

/-! ### Boxes -/

/-- A box `(a, b) × C` in the chart of a section. -/
structure Box where
  a : ℝ
  b : ℝ
  C : Set ℝ

namespace Box

variable (U : Section Q) (β : Box)

def reg : Set E := (stage U.k).φ '' (Ioo β.a β.b ×ˢ β.C)

def e0 : Set E := (stage U.k).φ '' ({β.a} ×ˢ β.C)

def e1 : Set E := (stage U.k).φ '' ({β.b} ×ˢ β.C)

/-- A box strictly inside `U`. -/
def Ok : Prop := (U.i : ℝ) < β.a ∧ β.a < β.b ∧ β.b < U.j + 1 ∧ RelOpen U β.C

variable {U β}

theorem Ok.a_mem (h : β.Ok U) {x : ℝ} (hx : x ∈ Icc β.a β.b) : x ∈ Icc (U.i : ℝ) (U.j + 1) :=
  ⟨by linarith [h.1, hx.1], by linarith [h.2.2.1, hx.2]⟩

theorem Ok.a_mem' (h : β.Ok U) {x : ℝ} (hx : x ∈ Icc β.a β.b) : x ∈ Ioo (U.i : ℝ) (U.j + 1) :=
  ⟨by linarith [h.1, hx.1], by linarith [h.2.2.1, hx.2]⟩

theorem Ok.y_mem (h : β.Ok U) {y : ℝ} (hy : y ∈ β.C) : y ∈ Icc (0 : ℝ) 1 :=
  heights_subset_Icc U (h.2.2.2.1 hy)

theorem Ok.mem_reg (h : β.Ok U) {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1))
    (hy : y ∈ Icc (0 : ℝ) 1) : (stage U.k).φ (x, y) ∈ β.reg U ↔ x ∈ Ioo β.a β.b ∧ y ∈ β.C := by
  constructor
  · rintro ⟨⟨x', y'⟩, ⟨hx', hy'⟩, he⟩
    have := φ_inj_U U (h.a_mem (Ioo_subset_Icc_self hx')) (h.y_mem hy') hx hy he
    rw [← this.1, ← this.2]; exact ⟨hx', hy'⟩
  · rintro ⟨hx', hy'⟩; exact ⟨(x, y), ⟨hx', hy'⟩, rfl⟩

theorem Ok.reg_subset (h : β.Ok U) : β.reg U ⊆ U.carrier := by
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact mem_carrier_of U (h.a_mem' (Ioo_subset_Icc_self hx)) (h.2.2.2.1 hy)

theorem Ok.reg_eq (h : β.Ok U) : ∃ O, IsOpen O ∧ β.reg U = Q.I ∩ O := by
  have hL := L_ge_U U
  obtain ⟨hi1, -, -⟩ := Section.bounds U
  choose! ε hε hεC using h.2.2.2.2
  set O := ⋃ y ∈ β.C, (stage U.k).φ '' (Ioo β.a β.b ×ˢ (Ioo (y - ε y) (y + ε y) ∩ Ioo 0 1))
  refine ⟨O, isOpen_biUnion fun y _ => isOpen_window U (by linarith [h.1])
    (by linarith [h.2.2.1]) isOpen_Ioo, Subset.antisymm (fun q hq => ⟨?_, ?_⟩) ?_⟩
  · exact (h.reg_subset hq).1
  · obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hq
    refine mem_biUnion hy ⟨(x, y), ⟨hx, ⟨by linarith [hε y hy], by linarith [hε y hy]⟩,
      heights_subset_Ioo U (h.2.2.2.1 hy)⟩, rfl⟩
  · rintro q ⟨hqI, hqO⟩
    obtain ⟨y, hy, ⟨x', y'⟩, ⟨hx', hy'1, hy'2⟩, rfl⟩ := mem_iUnion₂.1 hqO
    have hx'U := h.a_mem (Ioo_subset_Icc_self hx')
    have hy'H := mem_heights_of_I U hx'U (Ioo_subset_Icc_self hy'2) hqI
    refine ⟨(x', y'), ⟨hx', hεC y hy y' hy'H ?_⟩, rfl⟩
    rw [abs_lt]; constructor <;> linarith [hy'1.1, hy'1.2]

theorem Ok.e0_subset (h : β.Ok U) : β.e0 U ⊆ closure (β.reg U) := by
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  rw [mem_singleton_iff] at hx
  subst hx
  have hcont : ContinuousOn (fun t : ℝ => (stage U.k).φ (t, y)) (Icc β.a β.b) :=
    (stage U.k).emb.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => mem_rect_U U (h.a_mem ht) (h.y_mem hy))
  have hab := h.2.1
  have hmem : β.a ∈ closure (Ioo β.a β.b) := by
    rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩
  refine closure_mono ?_ (ContinuousWithinAt.mem_closure_image
    (f := fun t : ℝ => (stage U.k).φ (t, y)) ?_ hmem)
  · rintro _ ⟨t, ht, rfl⟩; exact ⟨(t, y), ⟨ht, hy⟩, rfl⟩
  · exact (hcont β.a ⟨le_rfl, hab.le⟩).mono Ioo_subset_Icc_self

theorem Ok.e1_subset (h : β.Ok U) : β.e1 U ⊆ closure (β.reg U) := by
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  rw [mem_singleton_iff] at hx
  subst hx
  have hcont : ContinuousOn (fun t : ℝ => (stage U.k).φ (t, y)) (Icc β.a β.b) :=
    (stage U.k).emb.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => mem_rect_U U (h.a_mem ht) (h.y_mem hy))
  have hab := h.2.1
  have hmem : β.b ∈ closure (Ioo β.a β.b) := by
    rw [closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩
  refine closure_mono ?_ (ContinuousWithinAt.mem_closure_image
    (f := fun t : ℝ => (stage U.k).φ (t, y)) ?_ hmem)
  · rintro _ ⟨t, ht, rfl⟩; exact ⟨(t, y), ⟨ht, hy⟩, rfl⟩
  · exact (hcont β.b ⟨hab.le, le_rfl⟩).mono Ioo_subset_Icc_self

end Box

/-- A splitting of a box minus `S`. -/
def Split (U : Section Q) (S : Set E) (β : Box) (A' B' : Set E) : Prop :=
  β.reg U \ S = A' ∪ B' ∧ Disjoint A' B' ∧ (∃ O, IsOpen O ∧ A' = Q.I ∩ O) ∧
    (∃ O, IsOpen O ∧ B' = Q.I ∩ O) ∧ β.e0 U ⊆ closure A' ∧ β.e1 U ⊆ closure B'

/-- The analogue of `G(S)` for boxes. -/
def GB (U : Section Q) (S : Set E) (β : Box) : Prop :=
  Disjoint S (β.e0 U ∪ β.e1 U) ∧ ∃ A' B', Split U S β A' B'

section sides

variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

/-- A horizontal segment of a box which misses `S` lies on one side of a splitting. -/
theorem seg_side (hβ : β.Ok U) (hsp : Split U S β A' B') {y : ℝ} (hy : y ∈ β.C) {s₁ s₂ : ℝ}
    (hs₁ : β.a ≤ s₁) (hs₂ : s₂ ≤ β.b)
    (hS : ∀ x ∈ Ioo s₁ s₂, (stage U.k).φ (x, y) ∉ S) :
    (∀ x ∈ Ioo s₁ s₂, (stage U.k).φ (x, y) ∈ A') ∨
      (∀ x ∈ Ioo s₁ s₂, (stage U.k).φ (x, y) ∈ B') := by
  obtain ⟨hAB, hd, ⟨OA, hOA, hA⟩, ⟨OB, hOB, hB⟩, -, -⟩ := hsp
  set seg := (stage U.k).φ '' (Ioo s₁ s₂ ×ˢ {y})
  have hmem : ∀ x ∈ Ioo s₁ s₂, (stage U.k).φ (x, y) ∈ A' ∪ B' := fun x hx => by
    rw [← hAB]
    exact ⟨⟨(x, y), ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy⟩, rfl⟩, hS x hx⟩
  have hsub : seg ⊆ A' ∪ B' := by rintro _ ⟨⟨x, y'⟩, ⟨hx, rfl⟩, rfl⟩; exact hmem x hx
  have hI : ∀ w ∈ A' ∪ B', w ∈ Q.I := by
    rintro w (h | h)
    · rw [hA] at h; exact h.1
    · rw [hB] at h; exact h.1
  have hpc : IsPreconnected seg := by
    refine (isPreconnected_Ioo.prod isPreconnected_singleton).image _ ?_
    refine (stage U.k).emb.cont.mono ?_
    rintro ⟨x, y'⟩ ⟨hx, rfl⟩
    exact mem_rect_U U (hβ.a_mem ⟨by linarith [hx.1], by linarith [hx.2]⟩) (hβ.y_mem hy)
  rcases isPreconnected_iff_subset_of_disjoint.1 hpc OA OB hOA hOB
    (fun w hw => by
      rcases hsub hw with h | h
      · rw [hA] at h; exact Or.inl h.2
      · rw [hB] at h; exact Or.inr h.2)
    (by
      ext w
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hw hwA hwB
      have hwI := hI w (hsub hw)
      exact Set.disjoint_left.1 hd (by rw [hA]; exact ⟨hwI, hwA⟩) (by rw [hB]; exact ⟨hwI, hwB⟩))
    with h | h
  · left; intro x hx
    have hw : (stage U.k).φ (x, y) ∈ seg := ⟨(x, y), ⟨hx, mem_singleton _⟩, rfl⟩
    rw [hA]; exact ⟨hI _ (hsub hw), h hw⟩
  · right; intro x hx
    have hw : (stage U.k).φ (x, y) ∈ seg := ⟨(x, y), ⟨hx, mem_singleton _⟩, rfl⟩
    rw [hB]; exact ⟨hI _ (hsub hw), h hw⟩

/-- A neighbourhood of a point of a box in which `S` does not meet the box. -/
theorem exists_S_free (hSc : IsClosed S) (hβ : β.Ok U) {x y : ℝ} (hx : x ∈ Icc β.a β.b)
    (hy : y ∈ β.C) (hq : (stage U.k).φ (x, y) ∉ S) :
    ∃ δ > 0, ∀ x' ∈ Icc β.a β.b, ∀ y' ∈ heights U, |x' - x| < δ → |y' - y| < δ →
      (stage U.k).φ (x', y') ∉ S := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hSc.isOpen_compl _ hq
  obtain ⟨δ, hδ, h⟩ := cont_U U (hβ.a_mem hx) (hβ.y_mem hy) hρ
  exact ⟨δ, hδ, fun x' hx' y' hy' h1 h2 => hball (h x' y' (hβ.a_mem hx')
    (heights_subset_Icc U hy') h1 h2)⟩

/-- The value of a point near which the chart stays in an open set. -/
theorem exists_stay (hβ : β.Ok U) {x y : ℝ} (hx : x ∈ Icc β.a β.b) (hy : y ∈ β.C) {O : Set E}
    (hO : IsOpen O) (hq : (stage U.k).φ (x, y) ∈ O) :
    ∃ δ > 0, ∀ y' ∈ Icc (0 : ℝ) 1, |y' - y| < δ → (stage U.k).φ (x, y') ∈ O := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO _ hq
  obtain ⟨δ, hδ, h⟩ := cont_U U (hβ.a_mem hx) (hβ.y_mem hy) hρ
  exact ⟨δ, hδ, fun y' hy' h2 => hball (h x y' (hβ.a_mem hx) hy' (by simpa using hδ) h2)⟩

/-- Near the left end of a box in `G(S)`, the box lies in the first part of the splitting. -/
theorem near_e0 (hSc : IsClosed S) (hβ : β.Ok U) (hSe : Disjoint S (β.e0 U ∪ β.e1 U))
    (hsp : Split U S β A' B') {y : ℝ} (hy : y ∈ β.C) :
    ∃ η > 0, ∀ x ∈ Ioo β.a (β.a + η), ∀ y' ∈ β.C, |y' - y| < η →
      (stage U.k).φ (x, y') ∈ A' := by
  have hβ' := hβ
  obtain ⟨hab0, hab, hb0, hC⟩ := hβ'
  have hi1 := (Section.bounds U).1
  have hL := L_ge_U U
  have hz0 : (stage U.k).φ (β.a, y) ∉ S := fun h =>
    Set.disjoint_left.1 hSe h (Or.inl ⟨(β.a, y), ⟨mem_singleton _, hy⟩, rfl⟩)
  obtain ⟨δ₀, hδ₀, hfree⟩ := exists_S_free hSc hβ ⟨le_rfl, hab.le⟩ hy hz0
  set δ := min δ₀ ((β.b - β.a) / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  have hδ1 : δ ≤ δ₀ := min_le_left _ _
  have hδb : β.a + δ < β.b := by linarith [min_le_right δ₀ ((β.b - β.a) / 2)]
  have hsegS : ∀ y' ∈ β.C, |y' - y| < δ → ∀ x ∈ Ioo β.a (β.a + δ),
      (stage U.k).φ (x, y') ∉ S :=
    fun y' hy' hyy x hx => hfree x ⟨hx.1.le, by linarith [hx.2]⟩ y' (hC.1 hy')
      (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]) (lt_of_lt_of_le hyy hδ1)
  have hside : ∀ y' ∈ β.C, |y' - y| < δ →
      (∀ x ∈ Ioo β.a (β.a + δ), (stage U.k).φ (x, y') ∈ A') ∨
        (∀ x ∈ Ioo β.a (β.a + δ), (stage U.k).φ (x, y') ∈ B') :=
    fun y' hy' hyy => seg_side hβ hsp hy' le_rfl hδb.le (hsegS y' hy' hyy)
  set x₀ := β.a + δ / 2 with hx₀def
  have hx₀ : x₀ ∈ Ioo β.a (β.a + δ) := ⟨by linarith, by linarith⟩
  have hx₀I : x₀ ∈ Icc β.a β.b := ⟨by linarith, by linarith⟩
  obtain ⟨hAB, hd, ⟨OA, hOA, hA⟩, ⟨OB, hOB, hB⟩, h0, -⟩ := hsp
  have hy01 := heights_subset_Ioo U (hC.1 hy)
  have hyA : (stage U.k).φ (x₀, y) ∈ A' := by
    rcases hside y hy (by simpa using hδ) with h | h
    · exact h x₀ hx₀
    exfalso
    have hxB := h x₀ hx₀
    rw [hB] at hxB
    obtain ⟨δ', hδ', hstay⟩ := exists_stay hβ hx₀I hy hOB hxB.2
    set η := min δ' (min δ (min y (1 - y)))
    have hη : 0 < η := lt_min hδ' (lt_min hδ (lt_min hy01.1 (by linarith [hy01.2])))
    have hη1 : η ≤ δ' := min_le_left _ _
    have hη2 : η ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    set N := (stage U.k).φ '' (Ioo (β.a - 1 / 2) x₀ ×ˢ (Ioo (y - η) (y + η) ∩ Ioo 0 1))
    have hN : IsOpen N := isOpen_window U (by linarith) (by linarith) isOpen_Ioo
    have hzN : (stage U.k).φ (β.a, y) ∈ N :=
      ⟨(β.a, y), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hy01⟩, rfl⟩
    obtain ⟨w, hwN, hwA⟩ :=
      _root_.mem_closure_iff.1 (h0 ⟨(β.a, y), ⟨mem_singleton _, hy⟩, rfl⟩) N hN hzN
    have hwR : w ∈ β.reg U := by
      have : w ∈ β.reg U \ S := by rw [hAB]; exact Or.inl hwA
      exact this.1
    obtain ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, rfl⟩ := hwR
    obtain ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂, hy₂'⟩, he⟩ := hwN
    have := (stage U.k).emb.inj (win_rect U (by linarith) (by linarith) hx₂ hy₂')
      (mem_rect_U U (hβ.a_mem (Ioo_subset_Icc_self hx₁)) (hβ.y_mem hy₁)) he
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    have hyy : |y₂ - y| < η := by rw [abs_lt]; constructor <;> linarith [hy₂.1, hy₂.2]
    have hB₂ : (stage U.k).φ (x₀, y₂) ∈ B' := by
      rw [hB]
      exact ⟨mem_I_of_heights U (hβ.a_mem hx₀I) (hC.1 hy₁),
        hstay y₂ (hβ.y_mem hy₁) (lt_of_lt_of_le hyy hη1)⟩
    rcases hside y₂ hy₁ (lt_of_lt_of_le hyy hη2) with h' | h'
    · exact Set.disjoint_left.1 hd (h' x₀ hx₀) hB₂
    · exact Set.disjoint_left.1 hd hwA (h' x₂ ⟨hx₁.1, by linarith [hx₂.2]⟩)
  have hyA' := hyA
  rw [hA] at hyA'
  obtain ⟨δ', hδ', hstay⟩ := exists_stay hβ hx₀I hy hOA hyA'.2
  refine ⟨min δ' (δ / 2), lt_min hδ' (by linarith), fun x hx y' hy' hyy => ?_⟩
  have hyy1 : |y' - y| < δ' := lt_of_lt_of_le hyy (min_le_left _ _)
  have hyy2 : |y' - y| < δ := by linarith [min_le_right δ' (δ / 2)]
  have hxx : x ∈ Ioo β.a (β.a + δ) := ⟨hx.1, by linarith [hx.2, min_le_right δ' (δ / 2)]⟩
  have hA₀ : (stage U.k).φ (x₀, y') ∈ A' := by
    rw [hA]
    exact ⟨mem_I_of_heights U (hβ.a_mem hx₀I) (hC.1 hy'), hstay y' (hβ.y_mem hy') hyy1⟩
  rcases hside y' hy' hyy2 with h' | h'
  · exact h' x hxx
  · exact absurd (h' x₀ hx₀) (Set.disjoint_left.1 hd hA₀)

/-- Near the right end of a box in `G(S)`, the box lies in the second part of the splitting. -/
theorem near_e1 (hSc : IsClosed S) (hβ : β.Ok U) (hSe : Disjoint S (β.e0 U ∪ β.e1 U))
    (hsp : Split U S β A' B') {y : ℝ} (hy : y ∈ β.C) :
    ∃ η > 0, ∀ x ∈ Ioo (β.b - η) β.b, ∀ y' ∈ β.C, |y' - y| < η →
      (stage U.k).φ (x, y') ∈ B' := by
  have hβ' := hβ
  obtain ⟨hab0, hab, hb0, hC⟩ := hβ'
  have hi1 := (Section.bounds U).1
  have hL := L_ge_U U
  have hz0 : (stage U.k).φ (β.b, y) ∉ S := fun h =>
    Set.disjoint_left.1 hSe h (Or.inr ⟨(β.b, y), ⟨mem_singleton _, hy⟩, rfl⟩)
  obtain ⟨δ₀, hδ₀, hfree⟩ := exists_S_free hSc hβ ⟨hab.le, le_rfl⟩ hy hz0
  set δ := min δ₀ ((β.b - β.a) / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  have hδ1 : δ ≤ δ₀ := min_le_left _ _
  have hδb : β.a < β.b - δ := by linarith [min_le_right δ₀ ((β.b - β.a) / 2)]
  have hsegS : ∀ y' ∈ β.C, |y' - y| < δ → ∀ x ∈ Ioo (β.b - δ) β.b,
      (stage U.k).φ (x, y') ∉ S :=
    fun y' hy' hyy x hx => hfree x ⟨by linarith [hx.1], hx.2.le⟩ y' (hC.1 hy')
      (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]) (lt_of_lt_of_le hyy hδ1)
  have hside : ∀ y' ∈ β.C, |y' - y| < δ →
      (∀ x ∈ Ioo (β.b - δ) β.b, (stage U.k).φ (x, y') ∈ A') ∨
        (∀ x ∈ Ioo (β.b - δ) β.b, (stage U.k).φ (x, y') ∈ B') :=
    fun y' hy' hyy => seg_side hβ hsp hy' hδb.le le_rfl (hsegS y' hy' hyy)
  set x₀ := β.b - δ / 2 with hx₀def
  have hx₀ : x₀ ∈ Ioo (β.b - δ) β.b := ⟨by linarith, by linarith⟩
  have hx₀I : x₀ ∈ Icc β.a β.b := ⟨by linarith, by linarith⟩
  obtain ⟨hAB, hd, ⟨OA, hOA, hA⟩, ⟨OB, hOB, hB⟩, -, h1⟩ := hsp
  have hy01 := heights_subset_Ioo U (hC.1 hy)
  have hyB : (stage U.k).φ (x₀, y) ∈ B' := by
    rcases hside y hy (by simpa using hδ) with h | h
    swap
    · exact h x₀ hx₀
    exfalso
    have hxA := h x₀ hx₀
    rw [hA] at hxA
    obtain ⟨δ', hδ', hstay⟩ := exists_stay hβ hx₀I hy hOA hxA.2
    set η := min δ' (min δ (min y (1 - y)))
    have hη : 0 < η := lt_min hδ' (lt_min hδ (lt_min hy01.1 (by linarith [hy01.2])))
    have hη1 : η ≤ δ' := min_le_left _ _
    have hη2 : η ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    set N := (stage U.k).φ '' (Ioo x₀ (β.b + 1 / 2) ×ˢ (Ioo (y - η) (y + η) ∩ Ioo 0 1))
    have hN : IsOpen N := isOpen_window U (by linarith) (by linarith) isOpen_Ioo
    have hzN : (stage U.k).φ (β.b, y) ∈ N :=
      ⟨(β.b, y), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hy01⟩, rfl⟩
    obtain ⟨w, hwN, hwB⟩ :=
      _root_.mem_closure_iff.1 (h1 ⟨(β.b, y), ⟨mem_singleton _, hy⟩, rfl⟩) N hN hzN
    have hwR : w ∈ β.reg U := by
      have : w ∈ β.reg U \ S := by rw [hAB]; exact Or.inr hwB
      exact this.1
    obtain ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, rfl⟩ := hwR
    obtain ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂, hy₂'⟩, he⟩ := hwN
    have := (stage U.k).emb.inj (win_rect U (by linarith) (by linarith) hx₂ hy₂')
      (mem_rect_U U (hβ.a_mem (Ioo_subset_Icc_self hx₁)) (hβ.y_mem hy₁)) he
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    have hyy : |y₂ - y| < η := by rw [abs_lt]; constructor <;> linarith [hy₂.1, hy₂.2]
    have hA₂ : (stage U.k).φ (x₀, y₂) ∈ A' := by
      rw [hA]
      exact ⟨mem_I_of_heights U (hβ.a_mem hx₀I) (hC.1 hy₁),
        hstay y₂ (hβ.y_mem hy₁) (lt_of_lt_of_le hyy hη1)⟩
    rcases hside y₂ hy₁ (lt_of_lt_of_le hyy hη2) with h' | h'
    · exact Set.disjoint_left.1 hd (h' x₂ ⟨by linarith [hx₂.1], hx₁.2⟩) hwB
    · exact Set.disjoint_left.1 hd hA₂ (h' x₀ hx₀)
  have hyB' := hyB
  rw [hB] at hyB'
  obtain ⟨δ', hδ', hstay⟩ := exists_stay hβ hx₀I hy hOB hyB'.2
  refine ⟨min δ' (δ / 2), lt_min hδ' (by linarith), fun x hx y' hy' hyy => ?_⟩
  have hyy1 : |y' - y| < δ' := lt_of_lt_of_le hyy (min_le_left _ _)
  have hyy2 : |y' - y| < δ := by linarith [min_le_right δ' (δ / 2)]
  have hxx : x ∈ Ioo (β.b - δ) β.b := ⟨by linarith [hx.1, min_le_right δ' (δ / 2)], hx.2⟩
  have hB₀ : (stage U.k).φ (x₀, y') ∈ B' := by
    rw [hB]
    exact ⟨mem_I_of_heights U (hβ.a_mem hx₀I) (hC.1 hy'), hstay y' (hβ.y_mem hy') hyy1⟩
  rcases hside y' hy' hyy2 with h' | h'
  · exact absurd hB₀ (Set.disjoint_left.1 hd (h' x₀ hx₀))
  · exact h' x hxx

/-- **The box form of Rudin's `Y(U)`.** Given a box `β ∈ G(S)` and a point `q = (x, y) ∉ S` in
its closure, there is a box `β' ∈ G(S)` inside `β`, over a closed and open neighbourhood of `y`
which avoids a given finite set, whose closure does not contain `q`. -/
theorem resolve (hSc : IsClosed S) (hβ : β.Ok U) (hG : GB U S β) {x y : ℝ}
    (hx : x ∈ Icc β.a β.b) (hy : y ∈ β.C) (hq : (stage U.k).φ (x, y) ∉ S) {F : Set ℝ}
    (hF : F.Finite) (hyF : y ∉ F) :
    ∃ β' : Box, β'.Ok U ∧ GB U S β' ∧ IsClosed β'.C ∧ y ∈ β'.C ∧ β'.C ⊆ β.C ∧
      Disjoint β'.C F ∧ β.a ≤ β'.a ∧ β'.b ≤ β.b ∧ x ∉ Icc β'.a β'.b := by
  obtain ⟨hSe, A', B', hsp⟩ := hG
  have hβ' := hβ
  obtain ⟨hab0, hab, hb0, hC⟩ := hβ'
  have hi1 := (Section.bounds U).1
  have hL := L_ge_U U
  have hy01 := heights_subset_Ioo U (hC.1 hy)
  obtain ⟨δ₀, hδ₀, hfree⟩ := exists_S_free hSc hβ hx hy hq
  set δ := min δ₀ ((β.b - β.a) / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  have hδ1 : δ ≤ δ₀ := min_le_left _ _
  set s₁ := max β.a (x - δ) with hs₁def
  set s₂ := min β.b (x + δ) with hs₂def
  have hs₁ : β.a ≤ s₁ := le_max_left _ _
  have hs₁' : x - δ ≤ s₁ := le_max_right _ _
  have hs₂ : s₂ ≤ β.b := min_le_left _ _
  have hs₂' : s₂ ≤ x + δ := min_le_right _ _
  have hs₁x : s₁ ≤ x := max_le hx.1 (by linarith)
  have hxs₂ : x ≤ s₂ := le_min hx.2 (by linarith)
  have hs12 : s₁ < s₂ :=
    max_lt (lt_min hab (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
  have hsegS : ∀ y' ∈ β.C, |y' - y| < δ → ∀ x' ∈ Ioo s₁ s₂, (stage U.k).φ (x', y') ∉ S :=
    fun y' hy' hyy x' hx' => hfree x' ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ y' (hC.1 hy')
      (by rw [abs_lt]; constructor <;> linarith [hx'.1, hx'.2]) (lt_of_lt_of_le hyy hδ1)
  have hside : ∀ y' ∈ β.C, |y' - y| < δ →
      (∀ x' ∈ Ioo s₁ s₂, (stage U.k).φ (x', y') ∈ A') ∨
        (∀ x' ∈ Ioo s₁ s₂, (stage U.k).φ (x', y') ∈ B') :=
    fun y' hy' hyy => seg_side hβ hsp hy' hs₁ hs₂ (hsegS y' hy' hyy)
  set x₀ := (s₁ + s₂) / 2 with hx₀def
  have hx₀ : x₀ ∈ Ioo s₁ s₂ := ⟨by linarith, by linarith⟩
  have hx₀I : x₀ ∈ Icc β.a β.b := ⟨by linarith, by linarith⟩
  have hsp' := hsp
  obtain ⟨hAB, hd, ⟨OA, hOA, hA⟩, ⟨OB, hOB, hB⟩, h0, h1⟩ := hsp'
  have hA'S : ∀ w ∈ A', w ∉ S := fun w hw => by
    have : w ∈ β.reg U \ S := by rw [hAB]; exact Or.inl hw
    exact this.2
  have hB'S : ∀ w ∈ B', w ∉ S := fun w hw => by
    have : w ∈ β.reg U \ S := by rw [hAB]; exact Or.inr hw
    exact this.2
  have hA'R : ∀ w ∈ A', w ∈ β.reg U := fun w hw => by
    have : w ∈ β.reg U \ S := by rw [hAB]; exact Or.inl hw
    exact this.1
  have hB'R : ∀ w ∈ B', w ∈ β.reg U := fun w hw => by
    have : w ∈ β.reg U \ S := by rw [hAB]; exact Or.inr hw
    exact this.1
  obtain ⟨εC, hεC, hεCs⟩ := hC.mono_heights hy
  obtain ⟨εF, hεF, hεFs⟩ := exists_far_finite hF hyF
  -- the new heights, given a neighbourhood size
  have mkC : ∀ ε, 0 < ε → ε ≤ min δ (min εC εF) → ∃ c d, c ∈ Ioo (y - ε) y ∧ d ∈ Ioo y (y + ε) ∧
      c ∉ heights U ∧ d ∉ heights U ∧ heights U ∩ Ioo c d ⊆ β.C ∧
      Disjoint (heights U ∩ Ioo c d) F ∧
      ∀ t ∈ heights U ∩ Ioo c d, t ∈ β.C ∧ |t - y| < ε := by
    intro ε hε hεle
    have hε1 : ε ≤ εC := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hε2 : ε ≤ εF := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨c, d, hc, hd', hcH, hdH⟩ := exists_clopen_nbhd U y hε
    have hnear : ∀ t ∈ heights U ∩ Ioo c d, |t - y| < ε := fun t ht => by
      rw [abs_lt]; constructor <;> linarith [ht.2.1, ht.2.2, hc.1, hd'.2]
    have hsubC : heights U ∩ Ioo c d ⊆ β.C := fun t ht =>
      hεCs ⟨ht.1, by linarith [(abs_lt.1 (hnear t ht)).1], by linarith [(abs_lt.1 (hnear t ht)).2]⟩
    refine ⟨c, d, hc, hd', hcH, hdH, hsubC, Set.disjoint_left.2 fun t ht htF =>
      hεFs t (lt_of_lt_of_le (hnear t ht) hε2) htF, fun t ht => ⟨hsubC ht, hnear t ht⟩⟩
  rcases hside y hy (by simpa using hδ) with hsA | hsB
  · -- the segment through `q` lies in `A'`: cut it off on the right of `q`
    have hxb : x < β.b := by
      rcases lt_or_eq_of_le hx.2 with h | h
      · exact h
      exfalso
      obtain ⟨η, hη, hnear⟩ := near_e1 hSc hβ hSe hsp hy
      have hs₂b : s₂ = β.b := by rw [hs₂def, h]; exact min_eq_left (by linarith)
      set x' := (max s₁ (β.b - η) + β.b) / 2 with hx'def
      have hm1 : s₁ ≤ max s₁ (β.b - η) := le_max_left _ _
      have hm2 : β.b - η ≤ max s₁ (β.b - η) := le_max_right _ _
      have hm3 : max s₁ (β.b - η) < β.b := max_lt (by linarith) (by linarith)
      exact Set.disjoint_left.1 hd (hsA x' ⟨by linarith, by linarith⟩)
        (hnear x' ⟨by linarith, by linarith⟩ y hy (by simpa using hη))
    have hφA : (stage U.k).φ (x₀, y) ∈ OA := by
      have := hsA x₀ hx₀; rw [hA] at this; exact this.2
    obtain ⟨δ', hδ', hstay⟩ := exists_stay hβ hx₀I hy hOA hφA
    set ε := min (min δ (min εC εF)) δ'
    have hε : 0 < ε := lt_min (lt_min hδ (lt_min hεC hεF)) hδ'
    obtain ⟨c, d, hc, hd', hcH, hdH, hsubC, hdisF, hnear⟩ := mkC ε hε (min_le_left _ _)
    set C' := heights U ∩ Ioo c d
    have hxs : x < s₂ := lt_min hxb (by linarith)
    set a' := (x + s₂) / 2 with ha'def
    have ha' : a' ∈ Ioo s₁ s₂ := ⟨by linarith, by linarith⟩
    -- on the new heights, the segment lies in `A'`
    have hCA : ∀ t ∈ C', ∀ x' ∈ Ioo s₁ s₂, (stage U.k).φ (x', t) ∈ A' := by
      intro t ht x' hx'
      obtain ⟨htC, htn⟩ := hnear t ht
      have h1' : |t - y| < δ := lt_of_lt_of_le htn ((min_le_left _ _).trans (min_le_left _ _))
      have h2' : |t - y| < δ' := lt_of_lt_of_le htn (min_le_right _ _)
      have hA₀ : (stage U.k).φ (x₀, t) ∈ A' := by
        rw [hA]; exact ⟨mem_I_of_heights U (hβ.a_mem hx₀I) ht.1, hstay t (hβ.y_mem htC) h2'⟩
      rcases hside t htC h1' with h | h
      · exact h x' hx'
      · exact absurd (h x₀ hx₀) (Set.disjoint_left.1 hd hA₀)
    have hβ'ok : (⟨a', β.b, C'⟩ : Box).Ok U :=
      ⟨by linarith, by linarith, hb0, (relOpen_heights U).inter_Ioo c d⟩
    have hregsub : (⟨a', β.b, C'⟩ : Box).reg U ⊆ β.reg U := by
      rintro _ ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩
      exact ⟨(x', t), ⟨⟨by linarith [hx'.1], hx'.2⟩, hsubC ht⟩, rfl⟩
    have he0A : (⟨a', β.b, C'⟩ : Box).e0 U ⊆ A' := by
      rintro _ ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩
      rw [mem_singleton_iff] at hx'
      subst hx'
      exact hCA t ht a' ha'
    have he1 : (⟨a', β.b, C'⟩ : Box).e1 U ⊆ β.e1 U := by
      rintro _ ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩
      exact ⟨(x', t), ⟨hx', hsubC ht⟩, rfl⟩
    obtain ⟨O', hO', hreg'⟩ := hβ'ok.reg_eq
    refine ⟨⟨a', β.b, C'⟩, hβ'ok, ⟨?_, A' ∩ (⟨a', β.b, C'⟩ : Box).reg U,
      B' ∩ (⟨a', β.b, C'⟩ : Box).reg U, ?_, ?_, ⟨OA ∩ O', hOA.inter hO', ?_⟩,
      ⟨OB ∩ O', hOB.inter hO', ?_⟩, ?_, ?_⟩, isClosed_heights_inter U hcH hdH,
      ⟨hy01 |> fun _ => hC.1 hy, hc.2, hd'.1⟩, hsubC, hdisF, by linarith, le_rfl, ?_⟩
    · rw [Set.disjoint_left]
      rintro w hwS (hw | hw)
      · exact hA'S w (he0A hw) hwS
      · exact Set.disjoint_left.1 hSe hwS (Or.inr (he1 hw))
    · ext w
      constructor
      · rintro ⟨hw, hwS⟩
        have : w ∈ β.reg U \ S := ⟨hregsub hw, hwS⟩
        rw [hAB] at this
        rcases this with h | h
        · exact Or.inl ⟨h, hw⟩
        · exact Or.inr ⟨h, hw⟩
      · rintro (⟨h, hw⟩ | ⟨h, hw⟩)
        · exact ⟨hw, hA'S w h⟩
        · exact ⟨hw, hB'S w h⟩
    · exact Set.disjoint_of_subset inter_subset_left inter_subset_left hd
    · rw [hreg', hA]; ext w; simp only [mem_inter_iff]; tauto
    · rw [hreg', hB]; ext w; simp only [mem_inter_iff]; tauto
    · intro z hz
      have hzA := he0A hz
      have hzO : z ∈ OA := by rw [hA] at hzA; exact hzA.2
      refine closure_mono ?_ (mem_closure_inter_open (hβ'ok.e0_subset hz) hOA hzO)
      rintro w ⟨hwR, hwO⟩
      refine ⟨?_, hwR⟩
      rw [hA]; exact ⟨(hβ'ok.reg_subset hwR).1, hwO⟩
    · intro z hz
      have hz1 := h1 (he1 hz)
      obtain ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩ := hz
      rw [mem_singleton_iff] at hx'
      subst hx'
      set G := (stage U.k).φ '' (Ioo a' (β.b + 1 / 2) ×ˢ (Ioo c d ∩ Ioo 0 1))
      have hG : IsOpen G := isOpen_window U (by linarith) (by linarith) isOpen_Ioo
      have hzG : (stage U.k).φ (β.b, t) ∈ G :=
        ⟨(β.b, t), ⟨⟨by linarith, by linarith⟩, ht.2, heights_subset_Ioo U ht.1⟩, rfl⟩
      refine closure_mono ?_ (mem_closure_inter_open hz1 hG hzG)
      rintro w ⟨hwB, hwG⟩
      refine ⟨hwB, ?_⟩
      obtain ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, rfl⟩ := hB'R w hwB
      obtain ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂, hy₂'⟩, he⟩ := hwG
      have := (stage U.k).emb.inj (win_rect U (by linarith) (by linarith) hx₂ hy₂')
        (mem_rect_U U (hβ.a_mem (Ioo_subset_Icc_self hx₁)) (hβ.y_mem hy₁)) he
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨(x₂, y₂), ⟨⟨hx₂.1, hx₁.2⟩, hC.1 hy₁, hy₂⟩, rfl⟩
    · intro h; linarith [h.1]
  · -- the segment through `q` lies in `B'`: cut it off on the left of `q`
    have hxa : β.a < x := by
      rcases lt_or_eq_of_le hx.1 with h | h
      · exact h
      exfalso
      obtain ⟨η, hη, hnear⟩ := near_e0 hSc hβ hSe hsp hy
      have hs₁a : s₁ = β.a := by rw [hs₁def, ← h]; exact max_eq_left (by linarith)
      set x' := (min s₂ (β.a + η) + β.a) / 2 with hx'def
      have hm1 : min s₂ (β.a + η) ≤ s₂ := min_le_left _ _
      have hm2 : min s₂ (β.a + η) ≤ β.a + η := min_le_right _ _
      have hm3 : β.a < min s₂ (β.a + η) := lt_min (by linarith) (by linarith)
      exact Set.disjoint_left.1 hd (hnear x' ⟨by linarith, by linarith⟩ y hy (by simpa using hη))
        (hsB x' ⟨by linarith, by linarith⟩)
    have hφB : (stage U.k).φ (x₀, y) ∈ OB := by
      have := hsB x₀ hx₀; rw [hB] at this; exact this.2
    obtain ⟨δ', hδ', hstay⟩ := exists_stay hβ hx₀I hy hOB hφB
    set ε := min (min δ (min εC εF)) δ'
    have hε : 0 < ε := lt_min (lt_min hδ (lt_min hεC hεF)) hδ'
    obtain ⟨c, d, hc, hd', hcH, hdH, hsubC, hdisF, hnear⟩ := mkC ε hε (min_le_left _ _)
    set C' := heights U ∩ Ioo c d
    have hxs : s₁ < x := max_lt hxa (by linarith)
    set b' := (s₁ + x) / 2 with hb'def
    have hb' : b' ∈ Ioo s₁ s₂ := ⟨by linarith, by linarith⟩
    have hCB : ∀ t ∈ C', ∀ x' ∈ Ioo s₁ s₂, (stage U.k).φ (x', t) ∈ B' := by
      intro t ht x' hx'
      obtain ⟨htC, htn⟩ := hnear t ht
      have h1' : |t - y| < δ := lt_of_lt_of_le htn ((min_le_left _ _).trans (min_le_left _ _))
      have h2' : |t - y| < δ' := lt_of_lt_of_le htn (min_le_right _ _)
      have hB₀ : (stage U.k).φ (x₀, t) ∈ B' := by
        rw [hB]; exact ⟨mem_I_of_heights U (hβ.a_mem hx₀I) ht.1, hstay t (hβ.y_mem htC) h2'⟩
      rcases hside t htC h1' with h | h
      · exact absurd hB₀ (Set.disjoint_left.1 hd (h x₀ hx₀))
      · exact h x' hx'
    have hβ'ok : (⟨β.a, b', C'⟩ : Box).Ok U :=
      ⟨hab0, by linarith, by linarith, (relOpen_heights U).inter_Ioo c d⟩
    have hregsub : (⟨β.a, b', C'⟩ : Box).reg U ⊆ β.reg U := by
      rintro _ ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩
      exact ⟨(x', t), ⟨⟨hx'.1, by linarith [hx'.2]⟩, hsubC ht⟩, rfl⟩
    have he1B : (⟨β.a, b', C'⟩ : Box).e1 U ⊆ B' := by
      rintro _ ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩
      rw [mem_singleton_iff] at hx'
      subst hx'
      exact hCB t ht b' hb'
    have he0 : (⟨β.a, b', C'⟩ : Box).e0 U ⊆ β.e0 U := by
      rintro _ ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩
      exact ⟨(x', t), ⟨hx', hsubC ht⟩, rfl⟩
    obtain ⟨O', hO', hreg'⟩ := hβ'ok.reg_eq
    refine ⟨⟨β.a, b', C'⟩, hβ'ok, ⟨?_, A' ∩ (⟨β.a, b', C'⟩ : Box).reg U,
      B' ∩ (⟨β.a, b', C'⟩ : Box).reg U, ?_, ?_, ⟨OA ∩ O', hOA.inter hO', ?_⟩,
      ⟨OB ∩ O', hOB.inter hO', ?_⟩, ?_, ?_⟩, isClosed_heights_inter U hcH hdH,
      ⟨hC.1 hy, hc.2, hd'.1⟩, hsubC, hdisF, le_rfl, by linarith, ?_⟩
    · rw [Set.disjoint_left]
      rintro w hwS (hw | hw)
      · exact Set.disjoint_left.1 hSe hwS (Or.inl (he0 hw))
      · exact hB'S w (he1B hw) hwS
    · ext w
      constructor
      · rintro ⟨hw, hwS⟩
        have : w ∈ β.reg U \ S := ⟨hregsub hw, hwS⟩
        rw [hAB] at this
        rcases this with h | h
        · exact Or.inl ⟨h, hw⟩
        · exact Or.inr ⟨h, hw⟩
      · rintro (⟨h, hw⟩ | ⟨h, hw⟩)
        · exact ⟨hw, hA'S w h⟩
        · exact ⟨hw, hB'S w h⟩
    · exact Set.disjoint_of_subset inter_subset_left inter_subset_left hd
    · rw [hreg', hA]; ext w; simp only [mem_inter_iff]; tauto
    · rw [hreg', hB]; ext w; simp only [mem_inter_iff]; tauto
    · intro z hz
      have hz0 := h0 (he0 hz)
      obtain ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩ := hz
      rw [mem_singleton_iff] at hx'
      subst hx'
      set G := (stage U.k).φ '' (Ioo (β.a - 1 / 2) b' ×ˢ (Ioo c d ∩ Ioo 0 1))
      have hG : IsOpen G := isOpen_window U (by linarith) (by linarith) isOpen_Ioo
      have hzG : (stage U.k).φ (β.a, t) ∈ G :=
        ⟨(β.a, t), ⟨⟨by linarith, by linarith⟩, ht.2, heights_subset_Ioo U ht.1⟩, rfl⟩
      refine closure_mono ?_ (mem_closure_inter_open hz0 hG hzG)
      rintro w ⟨hwA, hwG⟩
      refine ⟨hwA, ?_⟩
      obtain ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, rfl⟩ := hA'R w hwA
      obtain ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂, hy₂'⟩, he⟩ := hwG
      have := (stage U.k).emb.inj (win_rect U (by linarith) (by linarith) hx₂ hy₂')
        (mem_rect_U U (hβ.a_mem (Ioo_subset_Icc_self hx₁)) (hβ.y_mem hy₁)) he
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨(x₂, y₂), ⟨⟨hx₁.1, hx₂.2⟩, hC.1 hy₁, hy₂⟩, rfl⟩
    · intro z hz
      have hzB := he1B hz
      have hzO : z ∈ OB := by rw [hB] at hzB; exact hzB.2
      refine closure_mono ?_ (mem_closure_inter_open (hβ'ok.e1_subset hz) hOB hzO)
      rintro w ⟨hwR, hwO⟩
      refine ⟨?_, hwR⟩
      rw [hB]; exact ⟨(hβ'ok.reg_subset hwR).1, hwO⟩
    · intro h; linarith [h.2]

end sides

end Plane

end

end Erdos910.Rudin
