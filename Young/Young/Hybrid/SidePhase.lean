/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SideYoung
import Young.Hybrid.SepPair

/-!
# Moving side sieves along phases and shifts (Theorem 1.5, stage E2)

`SideSieve.phase`: a factor `ψ(c)` with `|ψ| ≤ 1` on the dual points. `SideSieve.weight`: a factor
`u_j(t)` with `|u| ≤ 1` on the family side. `SideSieve.shift`: translation in `t`.
`lamF_shift`: `λ_Φ(t) = λ_Φ(t - c₀) ⋅ (m / n)^{i c₀}`, so the kernel of a shifted family differs
from the unshifted one by a phase on the dual points.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {ι κ : Type*}

theorem SideSieve.phase {J : Finset ι} {S : Set ℝ} {Λ : ι → ℝ → κ → ℂ} {P : Finset κ} {D : ℝ}
    (h : SideSieve J S Λ P D) (ψ : κ → ℂ) (hψ : ∀ c ∈ P, ‖ψ c‖ ≤ 1) :
    SideSieve J S (fun j t c ↦ ψ c * Λ j t c) P D := by
  intro β hβ
  refine le_trans (sum_le_sum fun c hc ↦ ?_) (h β hβ)
  have e : sideSum J β (fun j t c ↦ ψ c * Λ j t c) c = ψ c * sideSum J β Λ c := by
    unfold sideSum
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← integral_const_mul]
    congr 1; funext t; ring
  rw [e, norm_mul, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hψ c hc))

theorem SideSieve.weight {J : Finset ι} {S : Set ℝ} {Λ : ι → ℝ → κ → ℂ} {P : Finset κ} {D : ℝ}
    (h : SideSieve J S Λ P D) (hD : 0 ≤ D) (u : ι → ℝ → ℂ) (hu : ∀ j, Continuous (u j))
    (hu1 : ∀ j t, ‖u j t‖ ≤ 1) :
    SideSieve J S (fun j t c ↦ u j t * Λ j t c) P D := by
  intro β hβ
  have hβ' : BetaIn S fun j t ↦ β j t * u j t :=
    ⟨hβ.1.mul hu, fun j t ht ↦ by simp only [hβ.2 j t ht, zero_mul]⟩
  have e : ∀ c, sideSum J β (fun j t c ↦ u j t * Λ j t c) c =
      sideSum J (fun j t ↦ β j t * u j t) Λ c := fun c ↦ by
    unfold sideSum
    refine sum_congr rfl fun j _ ↦ ?_
    congr 1; funext t; ring
  simp only [e]
  refine le_trans (h _ hβ') (mul_le_mul_of_nonneg_left ?_ hD)
  have := bnrm_mul_le (J := J) hβ.1 zero_le_one hu1
  rw [one_mul] at this
  exact pow_le_pow_left₀ (bnrm_nonneg _ _) this 2

theorem SideSieve.shift {J : Finset ι} {S : Set ℝ} {Λ : ι → ℝ → κ → ℂ} {P : Finset κ} {D : ℝ}
    (h : SideSieve J S Λ P D) (c₀ : ℝ) :
    SideSieve J {t | t - c₀ ∈ S} (fun j t c ↦ Λ j (t - c₀) c) P D := by
  intro β hβ
  set β₀ : ι → ℝ → ℂ := fun j t ↦ β j (t + c₀)
  have hβ₀ : BetaIn S β₀ := by
    refine ⟨fun j ↦ ⟨(hβ.1 j).1.comp (continuous_id.add continuous_const), ?_⟩,
      fun j t ht ↦ hβ.2 j _ (by simpa using ht)⟩
    exact (hβ.1 j).2.comp_homeomorph (Homeomorph.addRight c₀)
  have e : ∀ c, sideSum J β (fun j t c ↦ Λ j (t - c₀) c) c = sideSum J β₀ Λ c := fun c ↦ by
    unfold sideSum
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← integral_add_right_eq_self (μ := volume) (fun t ↦ β j t * Λ j (t - c₀) c) c₀]
    simp only [β₀, add_sub_cancel_right]
  have en : bnrm J β₀ = bnrm J β := by
    unfold bnrm
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    exact integral_add_right_eq_self (μ := volume) (fun t ↦ ‖β j t‖ ^ 2) c₀
  simp only [e]
  rw [← en]
  exact h β₀ hβ₀

/-- The phase relating `λ_Φ(t)` and `λ_Φ(t - c₀)`. -/
noncomputable def shiftPh (c₀ : ℝ) (p : ℕ × ℕ) : ℂ :=
  Complex.exp ((c₀ * (Real.log p.1 - Real.log p.2) : ℝ) * Complex.I)

theorem norm_shiftPh (c₀ : ℝ) (p : ℕ × ℕ) : ‖shiftPh c₀ p‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem lamF_shift (Φ : ℕ → ℂ) (c₀ t : ℝ) (p : ℕ × ℕ) :
    lamF Φ t p = shiftPh c₀ p * lamF Φ (t - c₀) p := by
  unfold lamF shiftPh
  rw [mul_comm (Complex.exp ((c₀ * _ : ℝ) * Complex.I)), mul_assoc (Φ p.1 * _),
    ← Complex.exp_add]
  congr 2
  push_cast; ring

theorem lamF_unshift (Φ : ℕ → ℂ) (c₀ t : ℝ) (p : ℕ × ℕ) :
    lamF Φ (t - c₀) p = conj (shiftPh c₀ p) * lamF Φ t p := by
  rw [lamF_shift Φ c₀ t p, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self]
  rw [Complex.normSq_eq_norm_sq, norm_shiftPh]; simp

end Young.Hybrid
