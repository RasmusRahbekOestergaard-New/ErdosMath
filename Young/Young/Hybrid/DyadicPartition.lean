/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Separation

/-!
# A smooth dyadic partition of unity (blueprint, Prop. 5.5, Step 5)

`ω₀(x) = ρ(x) − ρ(2x)` with `ρ(x) = smoothTransition(2 − x)`, which is `1` for `x ≤ 1` and `0`
for `x ≥ 2`. Then `ω₀` is smooth with `tsupport ω₀ ⊆ [1/2, 2]` (`tsupport_omega0`), and the
dyadic sum telescopes: `∑_{j ≤ J+1} ω₀(2x/2^j) = 1` for `1/2 ≤ x ≤ 2^J` (`sum_omega0_eq_one`).
In `S_∞` it splits `D = m₁ − m₂` and `m₂` into dyadic ranges `V = 2^j/2` (the paper's `1 < V`
misses `D = 1`; starting at `V = 1/2` fixes it).
-/

open Finset
open scoped ContDiff

namespace Young.Hybrid

/-- `ρ(x) = smoothTransition(2 − x)`. -/
noncomputable def rhoCut (x : ℝ) : ℝ := Real.smoothTransition (2 - x)

/-- The dyadic bump `ω₀(x) = ρ(x) − ρ(2x)`. -/
noncomputable def omega0 (x : ℝ) : ℝ := rhoCut x - rhoCut (2 * x)

theorem rhoCut_of_le {x : ℝ} (hx : x ≤ 1) : rhoCut x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem rhoCut_of_ge {x : ℝ} (hx : 2 ≤ x) : rhoCut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem contDiff_omega0 : ContDiff ℝ ∞ omega0 := by
  unfold omega0 rhoCut
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).sub
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

theorem omega0_eq_zero {x : ℝ} (hx : x ∉ Set.Ioo (1 / 2 : ℝ) 2) : omega0 x = 0 := by
  unfold omega0
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
  rcases hx with h | h
  · rw [rhoCut_of_le (by linarith), rhoCut_of_le (by linarith), sub_self]
  · rw [rhoCut_of_ge h, rhoCut_of_ge (by linarith), sub_self]

theorem tsupport_omega0 : tsupport omega0 ⊆ Set.Icc (1 / 2) 2 := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  by_contra h
  exact hx (omega0_eq_zero fun h' ↦ h (Set.Ioo_subset_Icc_self h'))

theorem abs_omega0_le (x : ℝ) : |omega0 x| ≤ 1 := by
  unfold omega0 rhoCut
  have h1 := Real.smoothTransition.nonneg (2 - x)
  have h2 := Real.smoothTransition.le_one (2 - x)
  have h3 := Real.smoothTransition.nonneg (2 - 2 * x)
  have h4 := Real.smoothTransition.le_one (2 - 2 * x)
  rw [abs_le]; constructor <;> linarith

/-- **The dyadic partition of unity**: `∑_{j ≤ J+1} ω₀(2x/2^j) = 1` for `1/2 ≤ x ≤ 2^J`. -/
theorem sum_omega0_eq_one {x : ℝ} (hx : 1 / 2 ≤ x) {J : ℕ} (hJ : x ≤ 2 ^ J) :
    ∑ j ∈ range (J + 2), omega0 (2 * x / 2 ^ j) = 1 := by
  have e : ∀ j : ℕ, omega0 (2 * x / 2 ^ j) =
      rhoCut (4 * x / 2 ^ (j + 1)) - rhoCut (4 * x / 2 ^ j) := fun j ↦ by
    unfold omega0
    congr 2
    · rw [pow_succ]; field_simp; ring
    · field_simp; ring
  simp_rw [e]
  rw [sum_range_sub (fun j ↦ rhoCut (4 * x / 2 ^ j)), pow_zero, div_one]
  rw [rhoCut_of_ge (x := 4 * x) (by linarith), sub_zero]
  refine rhoCut_of_le ?_
  rw [div_le_one (by positivity), pow_add]
  norm_num
  linarith

end Young.Hybrid
