import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Polynomial.Reverse

open Complex Filter Topology Metric Set Function
open scoped ComplexConjugate

namespace ComplexAnalysisExtra

/-- The disc automorphism `z ↦ (z - a) / (1 - conj a * z)`. -/
noncomputable def mob (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

lemma one_sub_conj_mul_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 - conj a * z ≠ 0 := by
  intro h
  have : conj a * z = 1 := by linear_combination -h
  have h1 : ‖conj a * z‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg z]
  rw [this, norm_one] at h1
  exact lt_irrefl _ h1

lemma normSq_one_sub_sub (a z : ℂ) :
    normSq (1 - conj a * z) - normSq (z - a) = (1 - normSq a) * (1 - normSq z) := by
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im]
  ring

lemma norm_mob_lt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖mob a z‖ < 1 := by
  have hne := one_sub_conj_mul_ne_zero ha hz
  rw [mob, norm_div, div_lt_one (norm_pos_iff.2 hne)]
  have h1 : normSq a < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have h2 : normSq z < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have key := normSq_one_sub_sub a z
  have : normSq (z - a) < normSq (1 - conj a * z) := by nlinarith
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at this
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this

lemma mob_mapsTo {a : ℂ} (ha : ‖a‖ < 1) : MapsTo (mob a) (ball 0 1) (ball 0 1) := fun z hz => by
  rw [mem_ball_zero_iff] at hz ⊢; exact norm_mob_lt ha hz

lemma mob_self (a : ℂ) : mob a a = 0 := by simp [mob]

lemma mob_zero (a : ℂ) : mob a 0 = -a := by simp [mob]

lemma mob_neg_mob {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : mob (-a) (mob a z) = z := by
  have hne := one_sub_conj_mul_ne_zero ha hz
  have haa : 1 - conj a * a ≠ 0 := one_sub_conj_mul_ne_zero ha ha
  set w := mob a z with hw
  have hw' : w * (1 - conj a * z) = z - a := by rw [hw, mob, div_mul_cancel₀ _ hne]
  have hden : 1 + conj a * w ≠ 0 := by
    intro h; apply haa
    linear_combination (1 - conj a * z) * h - conj a * hw'
  simp only [mob, map_neg]
  rw [div_eq_iff (by rwa [neg_mul, sub_neg_eq_add])]
  linear_combination hw'

lemma differentiableOn_mob {a : ℂ} (ha : ‖a‖ < 1) : DifferentiableOn ℂ (mob a) (ball 0 1) :=
  fun z hz => by
    rw [mem_ball_zero_iff] at hz
    exact ((differentiableAt_id.sub_const a).div ((differentiableAt_const _).sub
      ((differentiableAt_const _).mul differentiableAt_id)) (one_sub_conj_mul_ne_zero ha hz)).differentiableWithinAt

lemma hasDerivAt_mob (a x : ℂ) (h : 1 - conj a * x ≠ 0) :
    HasDerivAt (mob a) ((1 - conj a * a) / (1 - conj a * x) ^ 2) x := by
  have h' : HasDerivAt (fun y => (y - a) / (1 - conj a * y)) _ x :=
    ((hasDerivAt_id' x).sub_const a).div
      ((hasDerivAt_const x (1 : ℂ)).sub ((hasDerivAt_id' x).const_mul (conj a))) h
  convert h' using 1
  congr 1; ring

end ComplexAnalysisExtra

open ComplexAnalysisExtra

theorem solution {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖deriv f z‖ * (1 - ‖z‖ ^ 2) ≤ 1 - ‖f z‖ ^ 2 := by
  set w := f z with hwdef
  have hw : ‖w‖ < 1 := mem_ball_zero_iff.1 (hf (mem_ball_zero_iff.2 hz))
  have hz' : ‖-z‖ < 1 := by rwa [norm_neg]
  set g := fun x => mob w (f (mob (-z) x)) with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (differentiableOn_mob hw).comp (hd.comp (differentiableOn_mob hz') (mob_mapsTo hz'))
      ((hf.comp (mob_mapsTo hz')))
  have hg0 : g 0 = 0 := by simp only [hg, mob_zero, neg_neg, ← hwdef, mob_self]
  have hgm : MapsTo g (ball 0 1) (closedBall (g 0) 1) := fun x hx => by
    rw [hg0]
    exact ball_subset_closedBall ((mob_mapsTo hw).comp (hf.comp (mob_mapsTo hz')) hx)
  have hle := norm_deriv_le_div_of_mapsTo_ball hgd hgm one_pos
  rw [div_one] at hle
  -- chain rule at 0
  have h1 : HasDerivAt (mob (-z)) (1 - ‖z‖ ^ 2 : ℂ) 0 := by
    have := hasDerivAt_mob (-z) 0 (by simp)
    convert this using 1
    rw [map_neg, mul_zero, sub_zero, one_pow, div_one, neg_mul_neg, Complex.conj_mul']
  have hfz : DifferentiableAt ℂ f z :=
    hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))
  have hm0 : mob (-z) 0 = z := by rw [mob_zero, neg_neg]
  have h2 : HasDerivAt f (deriv f z) (mob (-z) 0) := by rw [hm0]; exact hfz.hasDerivAt
  have hww : 1 - conj w * w ≠ 0 := one_sub_conj_mul_ne_zero hw hw
  have h3 : HasDerivAt (mob w) ((1 - conj w * w) / (1 - conj w * w) ^ 2) (f (mob (-z) 0)) := by
    rw [hm0]; exact hasDerivAt_mob w w hww
  have hch := h3.comp (0 : ℂ) (h2.comp (0 : ℂ) h1)
  rw [show (mob w ∘ f ∘ mob (-z)) = g from rfl] at hch
  rw [hch.deriv, Complex.conj_mul'] at hle
  have hw2 : (1 : ℝ) - ‖w‖ ^ 2 > 0 := by nlinarith [norm_nonneg w]
  have hz2 : (1 : ℝ) - ‖z‖ ^ 2 > 0 := by nlinarith [norm_nonneg z]
  have e : ((1 - (‖w‖ : ℂ) ^ 2) / (1 - (‖w‖ : ℂ) ^ 2) ^ 2) * (deriv f z * (1 - ‖z‖ ^ 2)) =
      ((deriv f z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) / ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) := by
    have : (1 - (‖w‖ : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast hw2.ne'
    push_cast; field_simp
  rw [e, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hz2.le,
    Real.norm_of_nonneg hw2.le, div_le_one hw2] at hle
  exact hle
