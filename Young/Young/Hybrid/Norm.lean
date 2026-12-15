/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Trivial

/-!
# The norm `Δ(Q, k, T, N)` as a number

`youngNorm Θ Q k T N` is the least `D ≥ 0` with `YoungBound Θ Q k T N D`. It exists for
`Q, T, N ≥ 1`, `k ≥ 1` by the trivial bound, and is attained (`youngBound_youngNorm`). The
monotonicity lemmas of Young's Section 2 compare `Δ` with itself, so they need it as a number.
-/

open Finset

namespace Young.Hybrid

variable {Θ : ThetaSel} {Q T N D D' : ℝ} {k : ℕ}

theorem youngBound_mono (h : YoungBound Θ Q k T N D) (hD : D ≤ D') : YoungBound Θ Q k T N D' :=
  fun α ↦ (h α).trans (mul_le_mul_of_nonneg_right hD (sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- `Δ(Q, k, T, N)`: the least `D ≥ 0` with `YoungBound Θ Q k T N D`. -/
noncomputable def youngNorm (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (T N : ℝ) : ℝ :=
  sInf {D | 0 ≤ D ∧ YoungBound Θ Q k T N D}

theorem youngNorm_le (hD : 0 ≤ D) (h : YoungBound Θ Q k T N D) : youngNorm Θ Q k T N ≤ D :=
  csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hD, h⟩

theorem youngNorm_nonneg (h : ∃ D, 0 ≤ D ∧ YoungBound Θ Q k T N D) : 0 ≤ youngNorm Θ Q k T N :=
  le_csInf h fun _ hx ↦ hx.1

theorem youngBound_youngNorm (h : ∃ D, 0 ≤ D ∧ YoungBound Θ Q k T N D) :
    YoungBound Θ Q k T N (youngNorm Θ Q k T N) := by
  intro α
  set S := ∑ p ∈ pairs N, ‖α p‖ ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ sq_nonneg _
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt : youngNorm Θ Q k T N < youngNorm Θ Q k T N + ε / (S + 1) := by
    have : 0 < ε / (S + 1) := by positivity
    linarith
  obtain ⟨D, ⟨hD0, hD⟩, hDlt⟩ := exists_lt_of_csInf_lt (s := {D | 0 ≤ D ∧ YoungBound Θ Q k T N D}) h hlt
  calc youngSum Θ Q k T N α ≤ D * S := hD α
    _ ≤ (youngNorm Θ Q k T N + ε / (S + 1)) * S := mul_le_mul_of_nonneg_right hDlt.le hS
    _ = youngNorm Θ Q k T N * S + ε * (S / (S + 1)) := by field_simp
    _ < youngNorm Θ Q k T N * S + ε := by
        have : S / (S + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
        nlinarith

theorem exists_youngBound (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T) (hN : 1 ≤ N) :
    ∃ D, 0 ≤ D ∧ YoungBound Θ Q k T N D := by
  refine ⟨_, ?_, trivial_bound hQ hk hT hN⟩
  have := Real.log_nonneg hN
  have := Real.log_nonneg hT
  positivity

/-- If `youngSum Θ ≤ (Δ/2 + E) ‖α‖²` for all `α`, then `Δ ≤ 2E`. -/
theorem youngNorm_le_of_self (h : ∃ D, 0 ≤ D ∧ YoungBound Θ Q k T N D) {E : ℝ} (hE : 0 ≤ E)
    (hself : YoungBound Θ Q k T N (youngNorm Θ Q k T N / 2 + E)) :
    YoungBound Θ Q k T N (2 * E) := by
  have h0 := youngNorm_nonneg h
  have h1 := youngNorm_le (by positivity) hself
  exact youngBound_mono (youngBound_youngNorm h) (by linarith)

theorem youngSum_congr {α β : ℕ × ℕ → ℂ} (h : ∀ x ∈ pairs N, α x = β x) :
    youngSum Θ Q k T N α = youngSum Θ Q k T N β := by
  unfold youngSum
  congr 1; ext t
  refine sum_congr rfl fun q _ ↦ sum_congr rfl fun χ _ ↦ sum_congr rfl fun θ _ ↦ ?_
  congr 2
  exact sum_congr rfl fun x hx ↦ by rw [h x hx]

end Young.Hybrid
