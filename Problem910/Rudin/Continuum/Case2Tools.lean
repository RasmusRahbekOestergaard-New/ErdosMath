import Rudin.Continuum.Lemma3
import Rudin.Continuum.Prep
import Rudin.Continuum.BlockG
import Rudin.Continuum.GNonempty

/-!
# Tools for Case 2(ii)

* `exit_point`: a path starting in `U ∩ S` and ending outside it leaves `S` while still in `U`,
  provided `S` meets the closure of `U` only inside `U`.
* `tube`, `near`: horizontal segments in a chart have neighbourhoods of heights.
* `not_isPreconnected_of_sep`, `sep_aux`: elementary separation facts.
-/

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

section exit

variable {X : Type} [TopologicalSpace X]

theorem exit_core {g : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    {U O Sc : Set X} (hO : IsOpen O) (hUO : ∀ x ∈ Icc a b, g x ∈ U ↔ g x ∈ O)
    (hSc : IsClosed Sc) (hcl : ∀ x ∈ Icc a b, g x ∈ closure U → g x ∈ Sc → g x ∈ U)
    (ha : g a ∈ U) (haS : g a ∈ Sc) (hb : ¬ (g b ∈ U ∧ g b ∈ Sc)) :
    ∃ p ∈ Icc a b, g p ∈ U ∧ g p ∉ Sc ∧ ∀ x ∈ Icc a p, g x ∈ U := by
  set T := {x | x ∈ Icc a b ∧ ¬ (g x ∈ U ∧ g x ∈ Sc)} with hT
  have hbT : b ∈ T := ⟨⟨hab, le_rfl⟩, hb⟩
  have hTne : T.Nonempty := ⟨b, hbT⟩
  have hTbdd : BddBelow T := ⟨a, fun x hx => hx.1.1⟩
  set c := sInf T with hc
  have hac : a ≤ c := le_csInf hTne (fun x hx => hx.1.1)
  have hcb : c ≤ b := csInf_le hTbdd hbT
  have below : ∀ x ∈ Icc a b, x < c → g x ∈ U ∧ g x ∈ Sc := by
    intro x hx hxc
    by_contra h
    exact absurd (csInf_le hTbdd ⟨hx, h⟩) (not_le.2 hxc)
  have hcI : c ∈ Icc a b := ⟨hac, hcb⟩
  have hgc : g c ∈ U ∧ g c ∈ Sc := by
    rcases eq_or_lt_of_le hac with h | h
    · rw [← h]; exact ⟨ha, haS⟩
    · have hmem : c ∈ closure (Ico a c) := by
        rw [closure_Ico h.ne]; exact ⟨h.le, le_rfl⟩
      have hcw : ContinuousWithinAt g (Ico a c) c :=
        (hg c hcI).mono (fun x hx => ⟨hx.1, hx.2.le.trans hcb⟩)
      have hcl' := hcw.mem_closure_image hmem
      have hsub : g '' Ico a c ⊆ U ∩ Sc := by
        rintro _ ⟨x, hx, rfl⟩
        exact below x ⟨hx.1, hx.2.le.trans hcb⟩ hx.2
      have h1 := closure_mono hsub hcl'
      have hS : g c ∈ Sc := hSc.closure_subset (closure_mono inter_subset_right h1)
      exact ⟨hcl c hcI (closure_mono inter_subset_left h1) hS, hS⟩
  have hcb' : c < b := by
    rcases eq_or_lt_of_le hcb with h | h
    · rw [h] at hgc; exact absurd hgc hb
    · exact h
  have hgO : g c ∈ O := (hUO c hcI).1 hgc.1
  have hnhds : g ⁻¹' O ∈ 𝓝[Icc a b] c := (hg c hcI).preimage_mem_nhdsWithin (hO.mem_nhds hgO)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
  obtain ⟨p, hpT, hp⟩ := exists_lt_of_csInf_lt hTne (show c < c + δ by linarith)
  have hcp : c ≤ p := csInf_le hTbdd hpT
  have near : ∀ x ∈ Icc a b, c ≤ x → x < c + δ → g x ∈ U := by
    intro x hx hcx hxδ
    refine (hUO x hx).2 (hball ⟨?_, hx⟩)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hpU := near p hpT.1 hcp hp
  refine ⟨p, hpT.1, hpU, fun h => hpT.2 ⟨hpU, h⟩, fun x hx => ?_⟩
  have hxI : x ∈ Icc a b := ⟨hx.1, hx.2.trans hpT.1.2⟩
  rcases lt_or_ge x c with h | h
  · exact (below x hxI h).1
  · exact near x hxI h (lt_of_le_of_lt hx.2 hp)

/-- **Exit point.** A path from a point of `U ∩ Sc` to a point outside `U ∩ Sc` leaves `Sc`
while still inside `U`, provided `Sc` meets the closure of `U` only inside `U`. -/
theorem exit_point {g : ℝ → X} {a b : ℝ} (hg : ContinuousOn g (uIcc a b))
    {U O Sc : Set X} (hO : IsOpen O) (hUO : ∀ x ∈ uIcc a b, g x ∈ U ↔ g x ∈ O)
    (hSc : IsClosed Sc) (hcl : ∀ x ∈ uIcc a b, g x ∈ closure U → g x ∈ Sc → g x ∈ U)
    (ha : g a ∈ U) (haS : g a ∈ Sc) (hb : ¬ (g b ∈ U ∧ g b ∈ Sc)) :
    ∃ p ∈ uIcc a b, g p ∈ U ∧ g p ∉ Sc ∧ ∀ x ∈ uIcc a p, g x ∈ U := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hg hUO hcl
    obtain ⟨p, hp, h1, h2, h3⟩ := exit_core hab hg hO hUO hSc hcl ha haS hb
    refine ⟨p, by rw [uIcc_of_le hab]; exact hp, h1, h2, ?_⟩
    rw [uIcc_of_le hp.1]; exact h3
  · rw [uIcc_of_ge hba] at hg hUO hcl
    have hneg : ∀ x, x ∈ Icc (-a) (-b) ↔ -x ∈ Icc b a := fun x => by
      simp only [mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hg' : ContinuousOn (fun x => g (-x)) (Icc (-a) (-b)) :=
      hg.comp continuous_neg.continuousOn (fun x hx => (hneg x).1 hx)
    obtain ⟨p, hp, h1, h2, h3⟩ := exit_core (g := fun x => g (-x)) (by linarith) hg' hO
      (fun x hx => hUO _ ((hneg x).1 hx)) hSc (fun x hx => hcl _ ((hneg x).1 hx))
      (by simpa using ha) (by simpa using haS) (by simpa using hb)
    refine ⟨-p, by rw [uIcc_of_ge hba]; exact (hneg p).1 hp, h1, h2, ?_⟩
    rw [uIcc_of_ge (show -p ≤ a by linarith [hp.1])]
    intro x hx
    have := h3 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa using this

end exit

section sep

variable {X : Type} [TopologicalSpace X]

/-- A union of two nonempty separated sets is not preconnected. -/
theorem not_isPreconnected_of_sep {Y P₁ P₂ : Set X} (hY : Y = P₁ ∪ P₂)
    (h1 : Disjoint (closure P₁) P₂) (h2 : Disjoint P₁ (closure P₂)) (n1 : P₁.Nonempty)
    (n2 : P₂.Nonempty) : ¬ IsPreconnected Y := by
  intro hpc
  obtain ⟨x, hxY, hx1, hx2⟩ := hpc (closure P₂)ᶜ (closure P₁)ᶜ isClosed_closure.isOpen_compl
    isClosed_closure.isOpen_compl
    (by
      rw [hY]; rintro x (hx | hx)
      · exact Or.inl (disjoint_left.1 h2 hx)
      · exact Or.inr (disjoint_right.1 h1 hx))
    (by obtain ⟨x, hx⟩ := n1; exact ⟨x, hY ▸ Or.inl hx, disjoint_left.1 h2 hx⟩)
    (by obtain ⟨x, hx⟩ := n2; exact ⟨x, hY ▸ Or.inr hx, disjoint_right.1 h1 hx⟩)
  rw [hY] at hxY
  rcases hxY with h | h
  · exact hx2 (subset_closure h)
  · exact hx1 (subset_closure h)

theorem sep_aux {L R V e₀ e₁ D F : Set X} (hL : IsClosed L) (hLR : Disjoint L R)
    (hLV : Disjoint L V) (hVR : Disjoint V R) (h0R : Disjoint e₀ R) (h1 : e₁ ⊆ F)
    (hDF : Disjoint (closure D) F) (hV : closure V ⊆ V ∪ e₀ ∪ e₁) :
    Disjoint (closure (L ∪ (V ∩ D))) (R ∪ (V ∩ F)) := by
  rw [closure_union, hL.closure_eq]
  rw [disjoint_left]
  rintro x (hxL | hxc) (hxR | hxF)
  · exact disjoint_left.1 hLR hxL hxR
  · exact disjoint_left.1 hLV hxL hxF.1
  · have hcV := closure_mono inter_subset_left hxc
    have hcD := closure_mono inter_subset_right hxc
    rcases hV hcV with (h | h) | h
    · exact disjoint_left.1 hVR h hxR
    · exact disjoint_left.1 h0R h hxR
    · exact disjoint_left.1 hDF hcD (h1 h)
  · exact disjoint_left.1 hDF (closure_mono inter_subset_right hxc) hxF.2

end sep

namespace Plane

open Chains
open RudinSeq (Section)

/-- **Tube lemma.** A horizontal segment of a chart mapped into an open set has a neighbourhood
of heights mapped into it. -/
theorem tube (Y : Section Q) {a b t : ℝ} (ha : (Y.i : ℝ) ≤ a) (hb : b ≤ Y.j + 1)
    (ht : t ∈ Icc (0 : ℝ) 1) {O : Set E} (hO : IsOpen O)
    (h : ∀ x ∈ Icc a b, (stage Y.k).φ (x, t) ∈ O) :
    ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc (0 : ℝ) 1, |y - t| < δ → (stage Y.k).φ (x, y) ∈ O := by
  obtain ⟨O', hO', hpre⟩ := continuousOn_iff'.1 (stage Y.k).emb.cont O hO
  have hK : IsCompact (Icc a b ×ˢ ({t} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
  have hmem : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc (0 : ℝ) 1 → (x, y) ∈ rect (stage Y.k).L :=
    fun hx hy => mem_rect_U Y ⟨ha.trans hx.1, hx.2.trans hb⟩ hy
  have hKO : Icc a b ×ˢ ({t} : Set ℝ) ⊆ O' := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [mem_singleton_iff] at hy; subst hy
    have : (x, y) ∈ (stage Y.k).φ ⁻¹' O ∩ rect (stage Y.k).L := ⟨h x hx, hmem hx ht⟩
    rw [hpre] at this; exact this.1
  obtain ⟨δ, hδ, hth⟩ := hK.exists_thickening_subset_open hO' hKO
  refine ⟨δ, hδ, fun x hx y hy hyt => ?_⟩
  have h1 : (x, y) ∈ O' := hth (mem_thickening_iff.2 ⟨(x, t), ⟨hx, rfl⟩, by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_lt hδ hyt⟩)
  have : (x, y) ∈ O' ∩ rect (stage Y.k).L := ⟨h1, hmem hx hy⟩
  rw [← hpre] at this; exact this.1

/-- Points near a point of a set open in `I` stay in the set. -/
theorem near (Y : Section Q) {P O : Set E} (hO : IsOpen O) (hP : P = Q.I ∩ O) {x₀ t₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (Y.i : ℝ) (Y.j + 1)) (ht₀ : t₀ ∈ heights Y)
    (h : (stage Y.k).φ (x₀, t₀) ∈ P) :
    ∃ δ > 0, ∀ x ∈ Icc (Y.i : ℝ) (Y.j + 1), ∀ y ∈ heights Y, |x - x₀| < δ → |y - t₀| < δ →
      (stage Y.k).φ (x, y) ∈ P := by
  rw [hP] at h ⊢
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO _ h.2
  obtain ⟨δ, hδ, hc⟩ := cont_U Y hx₀ (heights_subset_Icc Y ht₀) hρ
  exact ⟨δ, hδ, fun x hx y hy h1 h2 => ⟨mem_I_of_heights Y hx hy,
    hball (hc x y hx (heights_subset_Icc Y hy) h1 h2)⟩⟩

theorem carrier_open (U : Section Q) : U.carrier = Q.I ∩ interior U.links := rfl

/-- A horizontal segment of `Y`, inside `U`, from a point of `P` to a point of `P'`. -/
def Cross (Y U : Section Q) (P P' : Set E) : Prop :=
  ∃ t ∈ heights Y, ∃ x₁ x₂ : ℝ, (Y.i : ℝ) < x₁ ∧ x₁ < x₂ ∧ x₂ < Y.j + 1 ∧
    (((stage Y.k).φ (x₁, t) ∈ P ∧ (stage Y.k).φ (x₂, t) ∈ P') ∨
      ((stage Y.k).φ (x₁, t) ∈ P' ∧ (stage Y.k).φ (x₂, t) ∈ P)) ∧
    ∀ x ∈ Icc x₁ x₂, (stage Y.k).φ (x, t) ∈ U.carrier

theorem Cross.symm {Y U : Section Q} {P P' : Set E} (h : Cross Y U P P') : Cross Y U P' P := by
  obtain ⟨t, ht, x₁, x₂, h1, h12, h2, hc, hs⟩ := h
  exact ⟨t, ht, x₁, x₂, h1, h12, h2, hc.symm, hs⟩

theorem seg_cases {xs xp xf x ε : ℝ} (hf1 : xs - 2 * ε < xf) (hf2 : xf < xs + 2 * ε)
    (hx : x ∈ uIcc xf xp) : x ∈ uIcc xs xp ∨ |x - xs| < 2 * ε := by
  rw [mem_uIcc] at hx ⊢
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases le_total xs x with h | h <;>
    rcases le_total x xp with h' | h' <;>
    first
    | (left; left; constructor <;> linarith)
    | (left; right; constructor <;> linarith)
    | (right; rw [abs_sub_lt_iff]; constructor <;> linarith)

/-- **A crossing from a segment.** If a segment of `Y` inside `U` joins a point of `S` to a
point of `P`, then some segment of `Y` inside `U` joins a point of `P` to a point of `P'`. -/
theorem cross_of_seg {S P P' OP : Set E} (hOP : IsOpen OP) (hP : P = Q.I ∩ OP)
    (hPP' : Disjoint P P')
    (hsplit : ∀ R : Section Q, (R.carrier ∩ S).Nonempty → (P' ∩ R.carrier).Nonempty)
    (U Y : Section Q) {t xs xp : ℝ} (ht : t ∈ heights Y) (hxs : xs ∈ Ioo (Y.i : ℝ) (Y.j + 1))
    (hxp : xp ∈ Ioo (Y.i : ℝ) (Y.j + 1)) (hs : (stage Y.k).φ (xs, t) ∈ S)
    (hp : (stage Y.k).φ (xp, t) ∈ P) (hseg : ∀ x ∈ uIcc xs xp, (stage Y.k).φ (x, t) ∈ U.carrier) :
    Cross Y U P P' := by
  set φ := (stage Y.k).φ with hφ
  have hxsI : xs ∈ Icc (Y.i : ℝ) (Y.j + 1) := Ioo_subset_Icc_self hxs
  have hxpI : xp ∈ Icc (Y.i : ℝ) (Y.j + 1) := Ioo_subset_Icc_self hxp
  obtain ⟨δT, hδT, hT⟩ := tube Y (a := min xs xp) (b := max xs xp) (le_min hxsI.1 hxpI.1)
    (max_le hxsI.2 hxpI.2) (heights_subset_Icc Y ht) isOpen_interior
    (fun x hx => interior_mono subset_rfl (hseg x (by rw [uIcc]; exact hx)).2)
  obtain ⟨δP, hδP, hnP⟩ := near Y hOP hP hxpI ht hp
  obtain ⟨δU, hδU, hnU⟩ := near Y isOpen_interior (carrier_open U) hxsI ht
    (hseg xs left_mem_uIcc)
  set ε := min (min (min δT δP) δU) (min (xs - Y.i) (Y.j + 1 - xs)) / 4 with hε
  have hε0 : 0 < ε := by
    have : 0 < min (min (min δT δP) δU) (min (xs - Y.i) (Y.j + 1 - xs)) :=
      lt_min (lt_min (lt_min hδT hδP) hδU) (lt_min (by linarith [hxs.1]) (by linarith [hxs.2]))
    positivity
  have hm := min_le_left (min (min δT δP) δU) (min (xs - Y.i) (Y.j + 1 - xs))
  have hm' := min_le_right (min (min δT δP) δU) (min (xs - Y.i) (Y.j + 1 - xs))
  have e1 : 4 * ε ≤ δT := by
    linarith [min_le_left (min δT δP) δU, min_le_left δT δP]
  have e2 : 4 * ε ≤ δP := by
    linarith [min_le_left (min δT δP) δU, min_le_right δT δP]
  have e3 : 4 * ε ≤ δU := by linarith [min_le_right (min δT δP) δU]
  have e4 : 4 * ε ≤ xs - Y.i := by linarith [min_le_left (xs - Y.i) (Y.j + 1 - xs)]
  have e5 : 4 * ε ≤ Y.j + 1 - xs := by linarith [min_le_right (xs - Y.i) (Y.j + 1 - xs)]
  obtain ⟨R, u, v, g, hor, -, hy, hsub, himg, -⟩ := exists_block Y ht (x₁ := xs - ε)
    (x₂ := xs + ε) (by linarith) (by linarith) (by linarith) hε0
  have huv : xs - 2 * ε < min u v ∧ max u v < xs + 2 * ε ∧ min u v < xs ∧ xs < max u v := by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] at h1 h2 <;>
      refine ⟨lt_min (by linarith) (by linarith), max_lt (by linarith) (by linarith), ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hRc : R.carrier = φ '' (Ioo (min u v) (max u v) ×ˢ (g '' heights R)) := by
    rw [carrier_eq]; exact himg _ subset_rfl
  have hsR : φ (xs, t) ∈ R.carrier := by
    rw [hRc]; exact ⟨(xs, t), ⟨⟨huv.2.2.1, huv.2.2.2⟩, hy⟩, rfl⟩
  obtain ⟨f, hfP', hfR⟩ := hsplit R ⟨_, hsR, hs⟩
  rw [hRc] at hfR
  obtain ⟨⟨xf, tf⟩, ⟨hxf, htf⟩, rfl⟩ := hfR
  obtain ⟨htfY, htf'⟩ := hsub htf
  have htft : |tf - t| < ε := by rw [abs_lt]; constructor <;> linarith [htf'.1, htf'.2]
  have hf1 : xs - 2 * ε < xf := lt_trans huv.1 hxf.1
  have hf2 : xf < xs + 2 * ε := lt_trans hxf.2 huv.2.1
  have hxfY : xf ∈ Ioo (Y.i : ℝ) (Y.j + 1) := ⟨by linarith, by linarith⟩
  have hpf : φ (xp, tf) ∈ P := hnP xp hxpI tf htfY (by simp [hδP]) (by linarith)
  have hne : xf ≠ xp := by
    rintro rfl; exact disjoint_left.1 hPP' hpf hfP'
  have hseg' : ∀ x ∈ uIcc xf xp, φ (x, tf) ∈ U.carrier := by
    intro x hx
    have hxY : x ∈ Icc (Y.i : ℝ) (Y.j + 1) :=
      (ordConnected_Icc.uIcc_subset (Ioo_subset_Icc_self hxfY) hxpI) hx
    rcases seg_cases hf1 hf2 hx with h | h
    · refine ⟨mem_I_of_heights Y hxY htfY, ?_⟩
      exact hT x (by rw [uIcc] at h; exact h) tf (heights_subset_Icc Y htfY) (by linarith)
    · exact hnU x hxY tf htfY (by linarith) (by linarith)
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨tf, htfY, xf, xp, hxfY.1, h, hxp.2, Or.inr ⟨hfP', hpf⟩, fun x hx => hseg' x ?_⟩
    rw [uIcc_of_le h.le]; exact hx
  · refine ⟨tf, htfY, xp, xf, hxp.1, h, hxfY.2, Or.inl ⟨hpf, hfP'⟩, fun x hx => hseg' x ?_⟩
    rw [uIcc_of_ge h.le]; exact hx

theorem cont_seg (Y : Section Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {s : Set ℝ}
    (hs : s ⊆ Icc (Y.i : ℝ) (Y.j + 1)) : ContinuousOn (fun x => (stage Y.k).φ (x, t)) s :=
  (stage Y.k).emb.cont.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx => mem_rect_U Y (hs hx) ht)

/-- **Crossing or arc.** If a point of `S ∩ U` lies on the arc of height `t` of `Y`, then
either some segment of `Y` inside `U` joins `D` to `F`, or the whole arc lies in `S`. -/
theorem cross_or_arc {S D F OD OF : Set E} (hSc : IsClosed S) (hOD : IsOpen OD)
    (hD : D = Q.I ∩ OD) (hOF : IsOpen OF) (hF : F = Q.I ∩ OF) (hDF : Disjoint D F)
    (hcov : Q.I \ S ⊆ D ∪ F)
    (hsplit : ∀ R : Section Q, (R.carrier ∩ S).Nonempty →
      (D ∩ R.carrier).Nonempty ∧ (F ∩ R.carrier).Nonempty)
    {U : Section Q} (hUS : S ∩ closure U.carrier ⊆ U.carrier) (Y : Section Q) {t xs : ℝ}
    (ht : t ∈ heights Y) (hxs : xs ∈ Ioo (Y.i : ℝ) (Y.j + 1)) (hs : (stage Y.k).φ (xs, t) ∈ S)
    (hsU : (stage Y.k).φ (xs, t) ∈ U.carrier) :
    Cross Y U D F ∨ ∀ x ∈ Ioo (Y.i : ℝ) (Y.j + 1), (stage Y.k).φ (x, t) ∈ S := by
  by_cases hall : ∀ x ∈ Ioo (Y.i : ℝ) (Y.j + 1), (stage Y.k).φ (x, t) ∈ S
  · exact Or.inr hall
  left
  push Not at hall
  obtain ⟨x₁, hx₁, hx₁S⟩ := hall
  have hsub : uIcc xs x₁ ⊆ Ioo (Y.i : ℝ) (Y.j + 1) := ordConnected_Ioo.uIcc_subset hxs hx₁
  have hsubI : uIcc xs x₁ ⊆ Icc (Y.i : ℝ) (Y.j + 1) := hsub.trans Ioo_subset_Icc_self
  obtain ⟨p, hp, hpU, hpS, hseg⟩ := exit_point (g := fun x => (stage Y.k).φ (x, t))
    (cont_seg Y (heights_subset_Icc Y ht) hsubI) (U := U.carrier) (O := interior U.links)
    isOpen_interior
    (fun x hx => ⟨fun h => h.2, fun h => ⟨mem_I_of_heights Y (hsubI hx) ht, h⟩⟩) hSc
    (fun x _ h1 h2 => hUS ⟨h2, h1⟩) hsU hs (fun h => hx₁S h.2)
  have hpY := hsub hp
  have hseg' : ∀ x ∈ uIcc xs p, (stage Y.k).φ (x, t) ∈ U.carrier := hseg
  rcases hcov ⟨hpU.1, hpS⟩ with hpD | hpF
  · exact cross_of_seg hOD hD hDF (fun R hR => (hsplit R hR).2) U Y ht hxs hpY hs hpD hseg'
  · exact (cross_of_seg hOF hF hDF.symm (fun R hR => (hsplit R hR).1) U Y ht hxs hpY hs hpF
      hseg').symm

theorem block_of_seg {P₁ P₂ O₁ O₂ : Set E} (hO₁ : IsOpen O₁) (hP₁ : P₁ = Q.I ∩ O₁)
    (hO₂ : IsOpen O₂) (hP₂ : P₂ = Q.I ∩ O₂) {Y U : Section Q} {t x₁ x₂ : ℝ}
    (ht : t ∈ heights Y) (h1 : (Y.i : ℝ) < x₁) (h12 : x₁ < x₂) (h2 : x₂ < Y.j + 1)
    (hc1 : (stage Y.k).φ (x₁, t) ∈ P₁) (hc2 : (stage Y.k).φ (x₂, t) ∈ P₂)
    (hseg : ∀ x ∈ Icc x₁ x₂, (stage Y.k).φ (x, t) ∈ U.carrier) :
    ∃ V Z : Section Q, Z.IsStrip Y ∧ V.IsBlock Z ∧ V.carrier ⊆ U.carrier ∧
      ((V.end₀ ⊆ P₁ ∧ V.end₁ ⊆ P₂) ∨ (V.end₀ ⊆ P₂ ∧ V.end₁ ⊆ P₁)) := by
  set φ := (stage Y.k).φ with hφ
  have hx1I : x₁ ∈ Icc (Y.i : ℝ) (Y.j + 1) := ⟨h1.le, by linarith⟩
  have hx2I : x₂ ∈ Icc (Y.i : ℝ) (Y.j + 1) := ⟨by linarith, h2.le⟩
  obtain ⟨δT, hδT, hT⟩ := tube Y (a := x₁) (b := x₂) h1.le h2.le (heights_subset_Icc Y ht)
    isOpen_interior (fun x hx => (hseg x hx).2)
  obtain ⟨δ₁, hδ₁, hn₁⟩ := near Y hO₁ hP₁ hx1I ht hc1
  obtain ⟨δ₂, hδ₂, hn₂⟩ := near Y hO₂ hP₂ hx2I ht hc2
  obtain ⟨δU₁, hδU₁, hnU₁⟩ := near Y isOpen_interior (carrier_open U) hx1I ht
    (hseg x₁ ⟨le_rfl, h12.le⟩)
  obtain ⟨δU₂, hδU₂, hnU₂⟩ := near Y isOpen_interior (carrier_open U) hx2I ht
    (hseg x₂ ⟨h12.le, le_rfl⟩)
  set m := min (min (min δT δ₁) (min δ₂ δU₁)) (min δU₂ (min (x₁ - Y.i) (Y.j + 1 - x₂)))
    with hm
  have hm0 : 0 < m := lt_min (lt_min (lt_min hδT hδ₁) (lt_min hδ₂ hδU₁))
    (lt_min hδU₂ (lt_min (by linarith) (by linarith)))
  set ε := m / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hmle : ∀ z, m ≤ z → ε < z := fun z hz => by linarith
  have e1 : ε < δT := hmle _ (by simp only [hm, min_le_iff, le_refl, true_or])
  have e2 : ε < δ₁ := hmle _ (by simp only [hm, min_le_iff, le_refl, true_or, or_true])
  have e3 : ε < δ₂ := hmle _ (by simp only [hm, min_le_iff, le_refl, true_or, or_true])
  have e4 : ε < δU₁ := hmle _ (by simp only [hm, min_le_iff, le_refl, true_or, or_true])
  have e5 : ε < δU₂ := hmle _ (by simp only [hm, min_le_iff, le_refl, true_or, or_true])
  have e6 : ε < x₁ - Y.i := hmle _ (by simp only [hm, min_le_iff, le_refl, true_or, or_true])
  have e7 : ε < Y.j + 1 - x₂ := hmle _ (by simp only [hm, min_le_iff, le_refl, or_true])
  obtain ⟨V, u, v, g, hor, -, -, hsub, himg, hend, Z, hZ, hVZ⟩ :=
    exists_block_strip Y ht h1 h12 h2 hε0
  have huv : x₁ - ε < min u v ∧ max u v < x₂ + ε := by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] at h1 h2 <;>
      exact ⟨lt_min (by linarith) (by linarith), max_lt (by linarith) (by linarith)⟩
  have hgt : ∀ τ ∈ heights V, g τ ∈ heights Y ∧ |g τ - t| < ε := fun τ hτ => by
    obtain ⟨h1, h2⟩ := hsub ⟨τ, hτ, rfl⟩
    exact ⟨h1, by rw [abs_lt]; constructor <;> linarith [h2.1, h2.2]⟩
  refine ⟨V, Z, hZ, hVZ, ?_, ?_⟩
  · rw [carrier_eq, himg _ subset_rfl]
    rintro _ ⟨⟨x, _⟩, ⟨hx, ⟨τ, hτ, rfl⟩⟩, rfl⟩
    obtain ⟨hτY, hτt⟩ := hgt τ hτ
    have hxa : x₁ - ε < x := lt_trans huv.1 hx.1
    have hxb : x < x₂ + ε := lt_trans hx.2 huv.2
    have hxY : x ∈ Icc (Y.i : ℝ) (Y.j + 1) := ⟨by linarith, by linarith⟩
    rcases lt_or_ge x x₁ with hx1 | hx1
    · exact hnU₁ x hxY _ hτY (by rw [abs_lt]; constructor <;> linarith) (by linarith)
    rcases le_or_gt x x₂ with hx2 | hx2
    · exact ⟨mem_I_of_heights Y hxY hτY,
        hT x ⟨hx1, hx2⟩ _ (heights_subset_Icc Y hτY) (by linarith)⟩
    · exact hnU₂ x hxY _ hτY (by rw [abs_lt]; constructor <;> linarith) (by linarith)
  · have pt1 : ∀ w, |w - x₁| < ε → ∀ τ ∈ heights V, φ (w, g τ) ∈ P₁ := fun w hw τ hτ =>
      hn₁ w ⟨by rw [abs_lt] at hw; linarith [hw.1], by rw [abs_lt] at hw; linarith [hw.2]⟩ _
        (hgt τ hτ).1 (by linarith) (by linarith [(hgt τ hτ).2])
    have pt2 : ∀ w, |w - x₂| < ε → ∀ τ ∈ heights V, φ (w, g τ) ∈ P₂ := fun w hw τ hτ =>
      hn₂ w ⟨by rw [abs_lt] at hw; linarith [hw.1], by rw [abs_lt] at hw; linarith [hw.2]⟩ _
        (hgt τ hτ).1 (by linarith) (by linarith [(hgt τ hτ).2])
    have hE0 : ∀ P : Set E, (∀ τ ∈ heights V, φ (u, g τ) ∈ P) → V.end₀ ⊆ P := by
      intro P hP
      rw [end₀_eq]
      rintro _ ⟨⟨a, τ⟩, ⟨ha, hτ⟩, rfl⟩
      rw [mem_singleton_iff] at ha
      simp only at ha; subst ha
      rw [(hend τ hτ).1]; exact hP τ hτ
    have hE1 : ∀ P : Set E, (∀ τ ∈ heights V, φ (v, g τ) ∈ P) → V.end₁ ⊆ P := by
      intro P hP
      rw [end₁_eq]
      rintro _ ⟨⟨a, τ⟩, ⟨ha, hτ⟩, rfl⟩
      rw [mem_singleton_iff] at ha
      simp only at ha; subst ha
      rw [(hend τ hτ).2]; exact hP τ hτ
    rcases hor with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨hE0 _ (pt1 u hu), hE1 _ (pt2 v hv)⟩
    · exact Or.inr ⟨hE0 _ (pt2 u hu), hE1 _ (pt1 v hv)⟩

/-- **A block across a crossing.** -/
theorem block_cross {D F OD OF : Set E} (hOD : IsOpen OD) (hD : D = Q.I ∩ OD) (hOF : IsOpen OF)
    (hF : F = Q.I ∩ OF) {Y U : Section Q} (hc : Cross Y U D F) :
    ∃ V Z : Section Q, Z.IsStrip Y ∧ V.IsBlock Z ∧ V.carrier ⊆ U.carrier ∧
      ((V.end₀ ⊆ D ∧ V.end₁ ⊆ F) ∨ (V.end₀ ⊆ F ∧ V.end₁ ⊆ D)) := by
  obtain ⟨t, ht, x₁, x₂, h1, h12, h2, hcol | hcol, hseg⟩ := hc
  · exact block_of_seg hOD hD hOF hF ht h1 h12 h2 hcol.1 hcol.2 hseg
  · obtain ⟨V, Z, hZ, hVZ, hVU, hends⟩ := block_of_seg hOF hF hOD hD ht h1 h12 h2 hcol.1 hcol.2 hseg
    exact ⟨V, Z, hZ, hVZ, hVU, hends.symm⟩

theorem closure_carrier_subset (V : Section Q) :
    closure V.carrier ⊆ V.carrier ∪ V.end₀ ∪ V.end₁ := by
  intro z hz
  by_cases h : z ∈ V.carrier
  · exact Or.inl (Or.inl h)
  · have : z ∈ V.ends := by rw [← closure_diff_carrier]; exact ⟨hz, h⟩
    rcases this with h0 | h1
    exacts [Or.inl (Or.inr h0), Or.inr h1]

/-- **`S ∩ V` separates `I`** when the ends of `V` lie in the two sides `D`, `F` of `I \ S`. -/
theorem isSeparator_inter {S D F : Set E} (hSc : IsClosed S) (V : Section Q)
    (hDF : Disjoint (closure D) F) (hDF' : Disjoint D (closure F)) (hDS : Disjoint D S)
    (hFS : Disjoint F S) (hcov : V.carrier \ S ⊆ D ∪ F) (h0 : V.end₀ ⊆ D) (h1 : V.end₁ ⊆ F) :
    IsSeparator Q.I (S ∩ V.carrier) := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds V
  set φ := (stage V.k).φ with hφ
  set IS := Islice (base planeHomeomorph) (V.k + 1) with hIS
  have hI : Q.I = φ '' IS := I_eq V.k
  have hISr : IS ⊆ rect (stage V.k).L := Islice_subset_rect _ _
  set Lf := IS ∩ {p : ℝ × ℝ | p.1 ≤ V.i} with hLf
  set Rt := IS ∩ {p : ℝ × ℝ | (V.j : ℝ) + 1 ≤ p.1} with hRt
  have hcpt : ∀ {C : Set (ℝ × ℝ)}, IsClosed C → IsClosed (φ '' (IS ∩ C)) := fun hC =>
    ((isCompact_rect _).of_isClosed_subset ((isClosed_Islice _ _).inter hC)
      (inter_subset_left.trans hISr)).image_of_continuousOn
      ((stage V.k).emb.cont.mono (inter_subset_left.trans hISr)) |>.isClosed
  have hLc : IsClosed (φ '' Lf) := hcpt (isClosed_le continuous_fst continuous_const)
  have hRc : IsClosed (φ '' Rt) := hcpt (isClosed_le continuous_const continuous_fst)
  have hdisj : ∀ {A B : Set (ℝ × ℝ)}, A ⊆ rect (stage V.k).L → B ⊆ rect (stage V.k).L →
      (∀ p ∈ A, ∀ q ∈ B, p.1 ≠ q.1) → Disjoint (φ '' A) (φ '' B) := by
    intro A B hA hB hAB
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    exact hAB p hp q hq (by rw [(stage V.k).emb.inj (hA hp) (hB hq) he.symm])
  have hHr : ∀ {s : Set ℝ}, s ⊆ Icc (V.i : ℝ) (V.j + 1) → s ×ˢ heights V ⊆ rect (stage V.k).L :=
    fun hs => box_subset_rect V hs (heights_subset_Icc V)
  have hLr : Lf ⊆ rect (stage V.k).L := inter_subset_left.trans hISr
  have hRr : Rt ⊆ rect (stage V.k).L := inter_subset_left.trans hISr
  have hCr := hHr (s := Ioo (V.i : ℝ) (V.j + 1)) Ioo_subset_Icc_self
  have hE0r := hHr (s := {(V.i : ℝ)}) (singleton_subset_iff.2 ⟨le_rfl, by linarith⟩)
  have hE1r := hHr (s := {(V.j : ℝ) + 1}) (singleton_subset_iff.2 ⟨by linarith, le_rfl⟩)
  have hVc : V.carrier = φ '' (Ioo (V.i : ℝ) (V.j + 1) ×ˢ heights V) := carrier_eq V
  have hV0 : V.end₀ = φ '' ({(V.i : ℝ)} ×ˢ heights V) := end₀_eq V
  have hV1 : V.end₁ = φ '' ({(V.j : ℝ) + 1} ×ˢ heights V) := end₁_eq V
  have dLR : Disjoint (φ '' Lf) (φ '' Rt) := hdisj hLr hRr (fun p hp q hq h => by
    have := hp.2; have := hq.2; simp only [mem_ofPred_eq] at *; linarith)
  have dLV : Disjoint (φ '' Lf) V.carrier := by
    rw [hVc]; exact hdisj hLr hCr (fun p hp q hq h => by
      have := hp.2; have := hq.1.1; simp only [mem_ofPred_eq] at *; linarith)
  have dVR : Disjoint V.carrier (φ '' Rt) := by
    rw [hVc]; exact hdisj hCr hRr (fun p hp q hq h => by
      have := hp.1.2; have := hq.2; simp only [mem_ofPred_eq] at *; linarith)
  have d0R : Disjoint V.end₀ (φ '' Rt) := by
    rw [hV0]; exact hdisj hE0r hRr (fun p hp q hq h => by
      have := hp.1; have := hq.2; simp only [mem_ofPred_eq, mem_singleton_iff] at *; linarith)
  have d1L : Disjoint V.end₁ (φ '' Lf) := by
    rw [hV1]; exact hdisj hE1r hLr (fun p hp q hq h => by
      have := hp.1; have := hq.2; simp only [mem_ofPred_eq, mem_singleton_iff] at *; linarith)
  have hcl := closure_carrier_subset V
  have hcl' : closure V.carrier ⊆ V.carrier ∪ V.end₁ ∪ V.end₀ := fun z hz => by
    rcases hcl hz with (h | h) | h
    exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]
  set P₁ := φ '' Lf ∪ (V.carrier ∩ D) with hP₁
  set P₂ := φ '' Rt ∪ (V.carrier ∩ F) with hP₂
  have s1 : Disjoint (closure P₁) P₂ := sep_aux hLc dLR dLV dVR d0R h1 hDF hcl
  have s2 : Disjoint (closure P₂) P₁ :=
    sep_aux hRc dLR.symm dVR.symm dLV.symm d1L h0 (disjoint_comm.1 hDF') hcl'
  -- `S ∩ V` is closed
  have hSV : S ∩ V.carrier = S ∩ closure V.carrier := by
    apply Subset.antisymm (inter_subset_inter_right _ subset_closure)
    rintro z ⟨hzS, hz⟩
    refine ⟨hzS, ?_⟩
    rcases hcl hz with (h | h) | h
    · exact h
    · exact absurd hzS (disjoint_left.1 hDS (h0 h))
    · exact absurd hzS (disjoint_left.1 hFS (h1 h))
  have hVI : V.carrier ⊆ Q.I := inter_subset_left
  have hLI : φ '' Lf ⊆ Q.I := by rw [hI]; exact image_mono inter_subset_left
  have hRI : φ '' Rt ⊆ Q.I := by rw [hI]; exact image_mono inter_subset_left
  rw [isSeparator_iff]
  refine ⟨by rw [hSV]; exact hSc.inter isClosed_closure, inter_subset_right.trans hVI, ?_⟩
  refine not_isPreconnected_of_sep (P₁ := P₁) (P₂ := P₂) ?_ s1 (disjoint_comm.1 s2) ?_ ?_
  · apply Subset.antisymm
    · rintro z ⟨hzI, hzSV⟩
      rw [hI] at hzI
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hzI
      rcases le_or_gt x V.i with hx | hx
      · exact Or.inl (Or.inl ⟨(x, y), ⟨hxy, hx⟩, rfl⟩)
      rcases le_or_gt ((V.j : ℝ) + 1) x with hx' | hx'
      · exact Or.inr (Or.inl ⟨(x, y), ⟨hxy, hx'⟩, rfl⟩)
      have hy : y ∈ heights V := (mem_Islice_iff V ⟨hx.le, hx'.le⟩).1 hxy
      have hzV : φ (x, y) ∈ V.carrier := mem_carrier_of V ⟨hx, hx'⟩ hy
      rcases hcov ⟨hzV, fun h => hzSV ⟨h, hzV⟩⟩ with h | h
      · exact Or.inl (Or.inr ⟨hzV, h⟩)
      · exact Or.inr (Or.inr ⟨hzV, h⟩)
    · rintro z ((hz | hz) | (hz | hz))
      · exact ⟨hLI hz, fun h => disjoint_left.1 dLV hz h.2⟩
      · exact ⟨hVI hz.1, fun h => disjoint_left.1 hDS hz.2 h.1⟩
      · exact ⟨hRI hz, fun h => disjoint_left.1 dVR h.2 hz⟩
      · exact ⟨hVI hz.1, fun h => disjoint_left.1 hFS hz.2 h.1⟩
  · obtain ⟨y, hy⟩ := heights_nonempty V
    exact ⟨_, Or.inl ⟨((V.i : ℝ), y),
      ⟨(mem_Islice_iff V ⟨le_rfl, by linarith⟩).2 hy, le_refl (V.i : ℝ)⟩, rfl⟩⟩
  · obtain ⟨y, hy⟩ := heights_nonempty V
    exact ⟨_, Or.inl ⟨((V.j : ℝ) + 1, y),
      ⟨(mem_Islice_iff V ⟨by linarith, le_rfl⟩).2 hy, le_refl ((V.j : ℝ) + 1)⟩, rfl⟩⟩

end Plane

end

end Erdos910.Rudin
