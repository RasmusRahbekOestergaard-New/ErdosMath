import Mathlib
import Theorems.Thm_MilnorDynamics_schottky_bound

open Complex Metric Set Filter Topology
open scoped Real

theorem solution {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a b : ℂ} (hab : a ≠ b)
    (ha : ∀ z, f z ≠ a) (hb : ∀ z, f z ≠ b) (z w : ℂ) : f z = f w := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  set g : ℂ → ℂ := fun z => (f z - a) / (b - a) with hgdef
  have hg : Differentiable ℂ g := fun z => ((hf z).sub_const a).div_const _
  have hg0 : ∀ z, g z ≠ 0 := fun z h => ha z <| by
    simpa [hgdef, hba, sub_eq_zero] using h
  have hg1 : ∀ z, g z ≠ 1 := fun z h => hb z <| by
    rw [hgdef, div_eq_one_iff_eq hba, sub_left_inj] at h; exact h
  obtain ⟨C, -, hC⟩ := MilnorDynamics.schottky_bound (1 / 2) (by norm_num) (by norm_num) ‖g 0‖
    (norm_nonneg _)
  have hbd : ∀ w, ‖g w‖ ≤ C := by
    intro w
    set R : ℝ := 2 * ‖w‖ + 1 with hRdef
    have hR : 0 < R := by positivity
    have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
    have key := hC (fun u => g (R * u))
      (fun u _ => ((hg _).comp u ((differentiableAt_id).const_mul _)).differentiableWithinAt)
      (fun u _ => by simp [hg0, hg1]) (by simp) (w / R) (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_iff₀ hR]
        linarith [norm_nonneg w])
    simpa [mul_div_cancel₀ _ hR'] using key
  have hconst := hg.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨w, rfl⟩; exact hbd w⟩) z w
  simpa [hgdef, div_left_inj' hba] using hconst
