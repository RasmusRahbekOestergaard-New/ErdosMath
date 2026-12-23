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

end ComplexAnalysisExtra

open ComplexAnalysisExtra

theorem solution {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖(f z - f w) / (1 - conj (f w) * f z)‖ ≤ ‖(z - w) / (1 - conj w * z)‖ := by
  have hfw : ‖f w‖ < 1 := mem_ball_zero_iff.1 (hf (mem_ball_zero_iff.2 hw))
  have hw' : ‖-w‖ < 1 := by rwa [norm_neg]
  set g := fun u => mob (f w) (f (mob (-w) u))
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (differentiableOn_mob hfw).comp (hd.comp (differentiableOn_mob hw') (mob_mapsTo hw'))
      ((hf.comp (mob_mapsTo hw')))
  have hgm : MapsTo g (ball 0 1) (closedBall 0 1) := fun u hu =>
    ball_subset_closedBall (mob_mapsTo hfw (hf (mob_mapsTo hw' hu)))
  have hg0 : g 0 = 0 := by simp [g, mob_zero, mob_self]
  have hu : ‖mob w z‖ < 1 := norm_mob_lt hw hz
  have := norm_le_norm_of_mapsTo_ball hgd hgm hg0 hu
  simp only [g, mob_neg_mob hw hz] at this
  simpa [mob] using this
