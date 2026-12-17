/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.ArchSep
import Young.Hybrid.DyadicPartition

/-!
# The partition of unity in `r = t₁ - t₂` (Theorem 1.5, stage A2: Young's Definition 4.1)

`φ_Z(x) = ρ(x) ρ(-x)` is smooth and even, `1` on `|x| ≤ 1` and `0` on `|x| ≥ 2`;
`φ_D(x) = φ_Z(x) - φ_Z(2x)` is supported on `1/2 ≤ |x| ≤ 2`. For `|r| ≤ 2^J`,
`φ_Z(r) + Σ_{j < J} φ_D(r/2^{j+1}) = 1` (`archPartition`). Both pieces satisfy the hypotheses of
`archSep`: `φ_Z` with `T′ = 1` and `φ_D` with `T′ = 2^{j+1}` (`phiZ_supp`, `phiD_supp`), and both
have bounded first and second derivatives (`exists_bound_phiZ`, `exists_bound_phiD`).
-/

open Finset Set
open scoped ContDiff

namespace Young.Hybrid

/-- `φ_Z(x) = ρ(x) ρ(-x)`. -/
noncomputable def phiZ (x : ℝ) : ℝ := rhoCut x * rhoCut (-x)

/-- `φ_D(x) = φ_Z(x) - φ_Z(2x)`. -/
noncomputable def phiD (x : ℝ) : ℝ := phiZ x - phiZ (2 * x)

theorem contDiff_rhoCut : ContDiff ℝ ∞ rhoCut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem contDiff_phiZ : ContDiff ℝ ∞ phiZ :=
  contDiff_rhoCut.mul (contDiff_rhoCut.comp contDiff_neg)

theorem contDiff_phiD : ContDiff ℝ ∞ phiD :=
  contDiff_phiZ.sub (contDiff_phiZ.comp (contDiff_const.mul contDiff_id))

theorem phiZ_of_le {x : ℝ} (hx : |x| ≤ 1) : phiZ x = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rw [phiZ, rhoCut_of_le h2, rhoCut_of_le (by linarith), mul_one]

theorem phiZ_of_ge {x : ℝ} (hx : 2 ≤ |x|) : phiZ x = 0 := by
  rcases le_abs'.mp hx with h | h
  · rw [phiZ, rhoCut_of_ge (x := -x) (by linarith), mul_zero]
  · rw [phiZ, rhoCut_of_ge h, zero_mul]

theorem tsupport_phiZ : tsupport phiZ ⊆ {x | |x| ≤ 2} := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_le continuous_abs continuous_const)
  by_contra h
  exact hx (phiZ_of_ge (le_of_lt (not_le.mp h)))

theorem phiD_eq_zero {x : ℝ} (hx : |x| < 1 / 2 ∨ 2 < |x|) : phiD x = 0 := by
  unfold phiD
  rcases hx with h | h
  · rw [phiZ_of_le (by linarith [abs_nonneg x]), phiZ_of_le (by rw [abs_mul, abs_two]; linarith),
      sub_self]
  · rw [phiZ_of_ge h.le, phiZ_of_ge (by rw [abs_mul, abs_two]; linarith), sub_self]

theorem tsupport_phiD : tsupport phiD ⊆ {x | 1 / 2 ≤ |x| ∧ |x| ≤ 2} := by
  refine closure_minimal (fun x hx ↦ ?_)
    ((isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const))
  by_contra h
  rw [mem_setOf_eq, not_and_or, not_le, not_le] at h
  exact hx (phiD_eq_zero h)

/-- **The partition of unity** (Definition 4.1): `φ_Z(r) + Σ_{j<J} φ_D(r/2^{j+1}) = 1` for
`|r| ≤ 2^J`. -/
theorem archPartition {r : ℝ} {J : ℕ} (hr : |r| ≤ 2 ^ J) :
    phiZ r + ∑ j ∈ range J, phiD (r / 2 ^ (j + 1)) = 1 := by
  have e : ∀ j : ℕ, phiD (r / 2 ^ (j + 1)) = phiZ (r / 2 ^ (j + 1)) - phiZ (r / 2 ^ j) := by
    intro j
    unfold phiD
    congr 2
    rw [pow_succ]; field_simp
  simp_rw [e]
  rw [sum_range_sub (fun j ↦ phiZ (r / 2 ^ j)), pow_zero, div_one]
  rw [phiZ_of_le (x := r / 2 ^ J) ?_]
  · ring
  · rw [abs_div, abs_of_pos (pow_pos (two_pos : (0 : ℝ) < 2) J),
      div_le_one (pow_pos (two_pos : (0 : ℝ) < 2) J)]
    exact hr

theorem phiZ_supp : ∀ x ∈ tsupport phiZ, |x| ≤ 2 ∧ (1 : ℝ) ≤ 2 * (1 + 1 * |x|) := by
  intro x hx
  exact ⟨tsupport_phiZ hx, by linarith [abs_nonneg x]⟩

theorem phiD_supp {T' : ℝ} (hT : 0 ≤ T') :
    ∀ x ∈ tsupport phiD, |x| ≤ 2 ∧ T' ≤ 2 * (1 + T' * |x|) := by
  intro x hx
  obtain ⟨h1, h2⟩ := tsupport_phiD hx
  exact ⟨h2, by nlinarith⟩

theorem exists_bound_of_contDiff {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ M : ℝ, ∀ x, |φ x| ≤ M ∧ |deriv φ x| ≤ M ∧ |deriv (deriv φ) x| ≤ M := by
  have hc1 : HasCompactSupport (deriv φ) := hc.deriv
  have hc2 : HasCompactSupport (deriv (deriv φ)) := hc1.deriv
  have k1 : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have k2 : Continuous (deriv (deriv φ)) := by
    have := (hφ.iterate_deriv 2).continuous
    simpa using this
  obtain ⟨A, hA⟩ := hφ.continuous.bounded_above_of_compact_support hc
  obtain ⟨B, hB⟩ := k1.bounded_above_of_compact_support hc1
  obtain ⟨C, hC⟩ := k2.bounded_above_of_compact_support hc2
  refine ⟨max A (max B C), fun x ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (hA x).trans (le_max_left _ _)
  · exact (hB x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC x).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem hasCompactSupport_phiZ : HasCompactSupport phiZ :=
  HasCompactSupport.intro (isCompact_Icc (a := -2) (b := 2)) fun x hx ↦
    phiZ_of_ge (by by_contra h; exact hx (abs_le.mp (not_le.mp h).le))

theorem hasCompactSupport_phiD : HasCompactSupport phiD :=
  HasCompactSupport.intro (isCompact_Icc (a := -2) (b := 2)) fun x hx ↦
    phiD_eq_zero (Or.inr (by by_contra h; exact hx (abs_le.mp (not_lt.mp h))))

theorem exists_bound_phiZ :
    ∃ M : ℝ, ∀ x, |phiZ x| ≤ M ∧ |deriv phiZ x| ≤ M ∧ |deriv (deriv phiZ) x| ≤ M :=
  exists_bound_of_contDiff contDiff_phiZ hasCompactSupport_phiZ

theorem exists_bound_phiD :
    ∃ M : ℝ, ∀ x, |phiD x| ≤ M ∧ |deriv phiD x| ≤ M ∧ |deriv (deriv phiD) x| ≤ M :=
  exists_bound_of_contDiff contDiff_phiD hasCompactSupport_phiD

end Young.Hybrid
