import ElliottHalberstam.ExceptionalModuli

/-!
# Stage 9 — A fourth moment test for the full prime-counting maximum

This file separates the unconditional estimates from the missing
fourth-moment estimate. All exponents are real, with exact rational
values in the concrete tests.
-/

open Finset
open scoped Classical

namespace ElliottHalberstam

/-- Fourth powers of the worst residue errors on the exceptional moduli.
No hypothesis about the location of a maximising residue is imposed. -/
noncomputable def exceptionalFourth (σ θ A : ℝ) (x : ℕ) : ℝ :=
  ∑ q ∈ exceptionalModuli σ θ A x, E x q ^ 4

theorem fourth_sum_le_card_cube {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ S, f i) ^ 4 ≤ (S.card : ℝ) ^ 3 * ∑ i ∈ S, f i ^ 4 := by
  have hc (g : ι → ℝ) : (∑ i ∈ S, g i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, g i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) g
  have h := hc (fun i ↦ f i ^ 2)
  simp only [← pow_mul, show 2 * 2 = 4 from rfl] at h
  calc
    _ = ((∑ i ∈ S, f i) ^ 2) ^ 2 := by ring
    _ ≤ ((S.card : ℝ) * ∑ i ∈ S, f i ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (hc f) 2
    _ = (S.card : ℝ) ^ 2 * (∑ i ∈ S, f i ^ 2) ^ 2 := mul_pow _ _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (sq_nonneg (S.card : ℝ))).trans_eq (by ring)

/-- Finite inequality leading to the threshold 4 − 3θ. -/
theorem exceptional_sum_fourth_le (σ θ A : ℝ) (x : ℕ) :
    (∑ q ∈ exceptionalModuli σ θ A x, E x q) ^ 4 ≤
      (x : ℝ) ^ (3 * θ) * exceptionalFourth σ θ A x := by
  have hc : (exceptionalModuli σ θ A x).card ≤ ⌊(x : ℝ) ^ θ⌋₊ := by
    have hs : exceptionalModuli σ θ A x ⊆ Icc 1 ⌊(x : ℝ) ^ θ⌋₊ :=
      (filter_subset _ _).trans (primeWindow_subset σ θ x)
    simpa [Nat.card_Icc] using card_le_card hs
  have hd : ((exceptionalModuli σ θ A x).card : ℝ) ≤ (x : ℝ) ^ θ :=
    (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg x) θ))
  refine (fourth_sum_le_card_cube _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ by positivity)
  have he : (x : ℝ) ^ (3 * θ) = ((x : ℝ) ^ θ) ^ 3 := by
    rw [mul_comm]
    simpa using Real.rpow_mul_natCast (Nat.cast_nonneg x) θ 3
  rw [he]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hd _

/-- A sufficient moment target exactly at the critical exponent, with
logarithmic saving. This is a proposition, not a proved bound. -/
def CriticalFourth (σ θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K > (0 : ℝ), ∀ x : ℕ, 2 < x →
    exceptionalFourth σ θ A x ≤ K * (x : ℝ) ^ (4 - 3 * θ) / (Real.log x ^ A) ^ 4

theorem ehLevel_of_criticalFourth {σ θ : ℝ} (hσ : σ < 1 / 2) (hθ : θ ≤ 1)
    (h : CriticalFourth σ θ) : EHLevel θ := by
  apply (ehLevel_iff_primeWindow hσ θ).mpr
  apply primeWindow_of_exceptional hθ
  intro A hA
  obtain ⟨K, hK, hk⟩ := h A hA
  refine ⟨√(√K), by positivity, fun x hx ↦ ?_⟩
  have hx' : (2 : ℝ) < x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have he : (x : ℝ) ^ (3 * θ) * (x : ℝ) ^ (4 - 3 * θ) = (x : ℝ) ^ 4 := by
    rw [← Real.rpow_add hx0, show 3 * θ + (4 - 3 * θ) = 4 by ring]
    simp
  have hc : √(√K) ^ 4 = K := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt hK.le]
  have hb := (exceptional_sum_fourth_le σ θ A x).trans
    (mul_le_mul_of_nonneg_left (hk x hx) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [← pow_mul, ← pow_mul, show 2 * 2 = 4 from rfl]
  refine hb.trans_eq ?_
  rw [div_pow, mul_pow, hc, ← he]
  ring

/-- A strict power gain is sufficient even with a fixed log loss. -/
def FourthPowerBound (σ θ β : ℝ) (k : ℕ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K > (0 : ℝ), ∀ x : ℕ, 2 < x →
    exceptionalFourth σ θ A x ≤ K * (Real.log x ^ k * (x : ℝ) ^ β)

theorem criticalFourth_of_power {σ θ β : ℝ} {k : ℕ} (hβ : β < 4 - 3 * θ)
    (h : FourthPowerBound σ θ β k) : CriticalFourth σ θ := by
  intro A hA
  obtain ⟨K, hK, hk⟩ := h A hA
  obtain ⟨C, hC, hc⟩ := absorb k (show β + 1 - (4 - 3 * θ) < 1 by linarith)
    (show 0 < A * 4 by linarith)
  refine ⟨K * C, by positivity, fun x hx ↦ ?_⟩
  have hx' : (2 : ℝ) < x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  let t := 4 - 3 * θ - 1
  have he : (x : ℝ) ^ (β + 1 - (4 - 3 * θ)) * (x : ℝ) ^ t = (x : ℝ) ^ β := by
    rw [← Real.rpow_add hx0, show β + 1 - (4 - 3 * θ) + t = β by unfold t; ring]
  have hf : (x : ℝ) ^ (4 - 3 * θ) = (x : ℝ) * (x : ℝ) ^ t := by
    conv_rhs => lhs; rw [← Real.rpow_one (x : ℝ)]
    rw [← Real.rpow_add hx0, show 1 + t = 4 - 3 * θ by unfold t; ring]
  have hl : Real.log x ^ (A * 4) = (Real.log x ^ A) ^ 4 := by
    simpa using Real.rpow_mul_natCast hL.le A 4
  have ha := mul_le_mul_of_nonneg_right (hc x hx') (Real.rpow_nonneg hx0.le t)
  rw [mul_assoc, he, hl] at ha
  exact (hk x hx).trans ((mul_le_mul_of_nonneg_left ha hK.le).trans_eq (by rw [hf]; ring))

/-- Conditional bridge retaining all moduli and all reduced classes. -/
theorem ehLevel_of_fourthPower {σ θ β : ℝ} {k : ℕ} (hσ : σ < 1 / 2) (hθ : θ ≤ 1)
    (hβ : β < 4 - 3 * θ) (h : FourthPowerBound σ θ β k) : EHLevel θ :=
  ehLevel_of_criticalFourth hσ hθ (criticalFourth_of_power hβ h)

end ElliottHalberstam
