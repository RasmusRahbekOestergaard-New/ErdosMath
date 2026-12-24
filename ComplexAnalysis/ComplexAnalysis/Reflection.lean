import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.Deriv.Star

open Complex Set Topology Filter
open scoped ComplexConjugate

namespace ComplexAnalysisExtra

/-- **Schwarz reflection principle.** Let `U` be an open set symmetric under complex conjugation.
If `f` is continuous on the closed upper part `U ∩ {Im z ≥ 0}`, holomorphic on the open upper part
`U ∩ {Im z > 0}`, and real on the real axis, then `f` extends from `U ∩ {Im z ≥ 0}` to a holomorphic
function `F` on all of `U`, which satisfies `F(z̄) = conj (F z)`. -/
theorem schwarz_reflection {U : Set ℂ} (hU : IsOpen U) (hsymm : ∀ z ∈ U, conj z ∈ U) {f : ℂ → ℂ}
    (hc : ContinuousOn f (U ∩ {z | 0 ≤ z.im})) (hd : DifferentiableOn ℂ f (U ∩ {z | 0 < z.im}))
    (hreal : ∀ z ∈ U, z.im = 0 → (f z).im = 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ EqOn F f (U ∩ {z | 0 ≤ z.im}) ∧
      ∀ z ∈ U, F (conj z) = conj (F z) := by
  classical
  set G : ℂ → ℂ := fun z => conj (f (conj z)) with hG
  set F : ℂ → ℂ := fun z => if 0 ≤ z.im then f z else G z with hF
  have hfr : ∀ z ∈ U, z.im = 0 → conj z = z ∧ conj (f z) = f z := fun z hz h0 =>
    ⟨conj_eq_iff_im.2 h0, conj_eq_iff_im.2 (hreal z hz h0)⟩
  have hFf : ∀ z, 0 ≤ z.im → F z = f z := fun z h => if_pos h
  have hFG : ∀ z ∈ U, z.im ≤ 0 → F z = G z := by
    intro z hz hle
    by_cases h0 : z.im = 0
    · obtain ⟨h1, h2⟩ := hfr z hz h0
      simp only [hF, hG, h0, le_refl, if_true, h1, h2]
    · exact if_neg (by intro h; exact h0 (le_antisymm hle h))
  have hclosed_up : IsClosed {w : ℂ | 0 ≤ w.im} := isClosed_le continuous_const continuous_im
  have hclosed_down : IsClosed {w : ℂ | w.im ≤ 0} := isClosed_le continuous_im continuous_const
  -- continuity of `F` on `U`
  have hcont : ContinuousOn F U := by
    intro z hz
    have h1 : ContinuousWithinAt F (U ∩ {w | 0 ≤ w.im}) z := by
      by_cases hz0 : 0 ≤ z.im
      · exact (hc z ⟨hz, hz0⟩).congr (fun w hw => hFf w hw.2) (hFf z hz0)
      · apply continuousWithinAt_of_notMem_closure
        intro hcl
        exact hz0 (closure_minimal inter_subset_right hclosed_up hcl)
    have h2 : ContinuousWithinAt F (U ∩ {w | w.im ≤ 0}) z := by
      by_cases hz0 : z.im ≤ 0
      · have hfc : ContinuousWithinAt (fun w => f (conj w)) (U ∩ {w | w.im ≤ 0}) z :=
          (hc (conj z) ⟨hsymm z hz, by simpa using hz0⟩).comp continuous_conj.continuousWithinAt
            (fun w hw => ⟨hsymm w hw.1, by simpa using hw.2⟩)
        have hGc : ContinuousWithinAt G (U ∩ {w | w.im ≤ 0}) z :=
          continuous_conj.continuousAt.comp_continuousWithinAt hfc
        exact hGc.congr (fun w hw => hFG w hw.1 hw.2) (hFG z hz hz0)
      · apply continuousWithinAt_of_notMem_closure
        intro hcl
        exact hz0 (closure_minimal inter_subset_right hclosed_down hcl)
    have hU' : U ∩ {w | 0 ≤ w.im} ∪ U ∩ {w | w.im ≤ 0} = U := by
      ext w; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h; rcases le_total 0 w.im with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr ⟨h, h'⟩
    have := h1.union h2
    rwa [hU'] at this
  -- holomorphy of `F` off the real axis
  have hdiff : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ F z := by
    intro z hz h0
    rcases h0.lt_or_gt with hneg | hpos
    · have hfz : DifferentiableAt ℂ f (conj z) :=
        hd.differentiableAt ((hU.inter (isOpen_lt continuous_const continuous_im)).mem_nhds
          ⟨hsymm z hz, by simpa using hneg⟩)
      have hGz : DifferentiableAt ℂ G z := by
        have := DifferentiableAt.conj_conj hfz
        rwa [conj_conj] at this
      refine hGz.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hneg] with w hw
      exact if_neg (not_le.2 hw)
    · have hfz : DifferentiableAt ℂ f z :=
        hd.differentiableAt ((hU.inter (isOpen_lt continuous_const continuous_im)).mem_nhds ⟨hz, hpos⟩)
      refine hfz.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hpos] with w hw
      exact hFf w hw.le
  -- rectangles not crossing the real axis
  have hrect0 : ∀ z w : ℂ, Rectangle z w ⊆ U → 0 ∉ Ioo (min z.im w.im) (max z.im w.im) →
      (((∫ x : ℝ in z.re..w.re, F (x + z.im * I)) - ∫ x : ℝ in z.re..w.re, F (x + w.im * I)) +
        I • ∫ y : ℝ in z.im..w.im, F (w.re + y * I)) - I • ∫ y : ℝ in z.im..w.im, F (z.re + y * I)
        = 0 := by
    intro z w hR h0
    apply integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F z w (hcont.mono hR)
    intro p hp
    rw [mem_reProdIm] at hp
    have hpR : p ∈ Rectangle z w := by
      rw [Rectangle, mem_reProdIm, uIcc, uIcc]
      exact ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    refine (hdiff p (hR hpR) ?_).differentiableWithinAt
    intro hp0; rw [hp0] at hp; exact h0 hp.2
  -- all rectangles
  have hW : ∀ z w : ℂ, Rectangle z w ⊆ U → z.im ≤ w.im →
      wedgeIntegral z w F + wedgeIntegral w z F = 0 := by
    intro z w hR hle
    rw [wedgeIntegral_add_wedgeIntegral_eq]
    by_cases hcross : z.im < 0 ∧ 0 < w.im
    · set p : ℂ := (w.re : ℂ) with hp
      set q : ℂ := (z.re : ℂ) with hq
      have hpR : Rectangle z p ⊆ U := by
        refine (fun x hx => hR ?_)
        rw [Rectangle, mem_reProdIm] at hx ⊢
        simp only [hp, ofReal_re, ofReal_im] at hx
        exact ⟨hx.1, uIcc_subset_uIcc left_mem_uIcc
          (mem_uIcc.2 (Or.inl ⟨hcross.1.le, hcross.2.le⟩)) hx.2⟩
      have hqR : Rectangle q w ⊆ U := by
        refine (fun x hx => hR ?_)
        rw [Rectangle, mem_reProdIm] at hx ⊢
        simp only [hq, ofReal_re, ofReal_im] at hx
        exact ⟨hx.1, uIcc_subset_uIcc
          (mem_uIcc.2 (Or.inl ⟨hcross.1.le, hcross.2.le⟩)) right_mem_uIcc hx.2⟩
      have h1 := hrect0 z p hpR (by
        simp only [hp, ofReal_im, min_eq_left hcross.1.le, max_eq_right hcross.1.le,
          mem_Ioo, lt_irrefl, and_false, not_false_eq_true])
      have h2 := hrect0 q w hqR (by
        simp only [hq, ofReal_im, min_eq_left hcross.2.le, max_eq_right hcross.2.le,
          mem_Ioo, lt_irrefl, false_and, not_false_eq_true])
      simp only [hp, hq, ofReal_re, ofReal_im] at h1 h2
      have hint : ∀ a : ℝ, a ∈ uIcc z.re w.re → ∀ s t : ℝ, s ∈ uIcc z.im w.im → t ∈ uIcc z.im w.im →
          IntervalIntegrable (fun y : ℝ => F (a + y * I)) MeasureTheory.volume s t := by
        intro a ha s t hs ht
        apply ContinuousOn.intervalIntegrable
        refine hcont.comp (by fun_prop) (fun y hy => hR ?_)
        rw [Rectangle, mem_reProdIm]
        simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
          add_zero, add_im, mul_im, zero_add]
        exact ⟨ha, uIcc_subset_uIcc hs ht hy⟩
      have h0mem : (0 : ℝ) ∈ uIcc z.im w.im := mem_uIcc.2 (Or.inl ⟨hcross.1.le, hcross.2.le⟩)
      have h3 := intervalIntegral.integral_add_adjacent_intervals
        (hint w.re right_mem_uIcc _ _ left_mem_uIcc h0mem)
        (hint w.re right_mem_uIcc _ _ h0mem right_mem_uIcc)
      have h4 := intervalIntegral.integral_add_adjacent_intervals
        (hint z.re left_mem_uIcc _ _ left_mem_uIcc h0mem)
        (hint z.re left_mem_uIcc _ _ h0mem right_mem_uIcc)
      simp only [smul_eq_mul] at h1 h2 ⊢
      linear_combination h1 + h2 - I * h3 + I * h4
    · apply hrect0 z w hR
      rw [min_eq_left hle, max_eq_right hle, mem_Ioo]
      exact hcross
  have hcons : IsConservativeOn F U := by
    intro z w hR
    rw [← add_eq_zero_iff_eq_neg]
    rcases le_total z.im w.im with hle | hle
    · exact hW z w hR hle
    · have hR' : Rectangle w z ⊆ U := by
        rwa [Rectangle, uIcc_comm w.re, uIcc_comm w.im]
      rw [add_comm]
      exact hW w z hR' hle
  refine ⟨F, (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).1 ⟨hcons, hcont⟩,
    fun z hz => hFf z hz.2, fun z hz => ?_⟩
  rcases lt_trichotomy z.im 0 with hneg | h0 | hpos
  · have h1 : F (conj z) = f (conj z) := hFf _ (by simp; linarith)
    rw [h1, hFG z hz hneg.le, hG, conj_conj]
  · obtain ⟨h1, h2⟩ := hfr z hz h0
    rw [h1, hFf z h0.ge, h2]
  · rw [hFG (conj z) (hsymm z hz) (by simp; linarith), hFf z hpos.le, hG]
    simp only [conj_conj]

end ComplexAnalysisExtra
