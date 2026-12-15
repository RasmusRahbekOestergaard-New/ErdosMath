/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Push

/-!
# The bootstrap of Section 2: Theorems 1.5 and 1.6 imply Theorem 1.1

`H1 e`: `Δ ≪ X^ε (Q²kT + N^e)` and `H2 e`: `Δ ≪ X^ε ((Q²kT)^e + N)`, with `X = QkTN`.
The trivial bound gives `H2 2` (`h2_two`).  Young's Proposition 2.6 (`h1_of_h2`) and
Proposition 2.5 (`h2_of_h1`) improve `e` to `2 - 1/e`, and `H1 e` for `e` close to `1` gives
Theorem 1.1 (`theorem11_of_h1`).  This file: the setup, Lemmas 2.3 and 2.4, and the two ends of
the chain.
-/

open Finset Real

namespace Young.Hybrid

/-- `Δ(Q, k, T, N) ≪_ε (QkTN)^ε F(Q, k, T, N)`. -/
def HBound (F : ℝ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N →
    YoungBound Q k T N (C * (Q * k * T * N) ^ ε * F Q k T N)

/-- Young's hypothesis `H1(e)`: `Δ ≪ X^ε (Q²kT + N^e)`. -/
def H1 (e : ℝ) : Prop := HBound fun Q k T N ↦ Q ^ 2 * k * T + N ^ e

/-- Young's hypothesis `H2(e)`: `Δ ≪ X^ε ((Q²kT)^e + N)`. -/
def H2 (e : ℝ) : Prop := HBound fun Q k T N ↦ (Q ^ 2 * k * T) ^ e + N

theorem pairs_eq_empty {N : ℝ} (hN : N < 1) : pairs N = ∅ := by
  unfold pairs
  rw [Nat.floor_eq_zero.2 hN]
  simp

theorem youngBound_of_lt_one {Q T N D : ℝ} {k : ℕ} (hN : N < 1) : YoungBound Q k T N D := by
  intro α
  simp [youngSum, pairs_eq_empty hN]

theorem deltaPrimeBound_mono {Q T N D D' : ℝ} {k : ℕ} (h : DeltaPrimeBound Q k T N D)
    (hD : D ≤ D') : DeltaPrimeBound Q k T N D' :=
  fun X R U C ℓ hX hR hU hC hℓ hB hXC ↦ youngBound_mono (h X R U C ℓ hX hR hU hC hℓ hB hXC)
    (div_le_div_of_nonneg_right hD (by linarith))

/-- The shared part of Lemmas 2.3 and 2.4. -/
theorem deltaPrime_aux {X' R' U' C' : ℝ} {ℓ : ℕ} {B M : ℝ} (hX : 1 ≤ X') (hR : 1 ≤ R')
    (hU : 1 ≤ U') (hC : 1 ≤ C') (hℓ : 1 ≤ ℓ) (hB : X' * R' ^ 2 * ℓ * U' ≤ B) (hM : 0 ≤ M) :
    R' * ℓ * U' * (M / C') ≤ B ^ 3 * M ∧ 1 ≤ R' ^ 2 * ℓ * U' ∧
      X' * (R' ^ 2 * ℓ * U') ≤ B ∧ X' * (M / C') = M * (X' / C') ∧ M / C' ≤ M := by
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hS : 1 ≤ R' ^ 2 * ℓ * U' := by
    have : 1 ≤ R' ^ 2 := one_le_pow₀ hR
    have := one_le_mul_of_one_le_of_one_le this hℓ'
    exact one_le_mul_of_one_le_of_one_le this hU
  have hXS : X' * (R' ^ 2 * ℓ * U') ≤ B := by
    have e : X' * (R' ^ 2 * ℓ * U') = X' * R' ^ 2 * ℓ * U' := by ring
    linarith
  have hSB : R' ^ 2 * ℓ * U' ≤ B := le_trans (le_mul_of_one_le_left (by linarith) hX) hXS
  have hR2 : R' ≤ R' ^ 2 := by nlinarith
  have hU1 : 1 ≤ (ℓ : ℝ) * U' := one_le_mul_of_one_le_of_one_le hℓ' hU
  have hRS : R' ^ 2 ≤ R' ^ 2 * ℓ * U' := by
    rw [mul_assoc]; exact le_mul_of_one_le_right (by positivity) hU1
  have hRB : R' ≤ B := by linarith
  have hℓB : (ℓ : ℝ) ≤ B := by
    have : (ℓ : ℝ) ≤ ℓ * (R' ^ 2 * U') :=
      le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hU)
    have e : (ℓ : ℝ) * (R' ^ 2 * U') = R' ^ 2 * ℓ * U' := by ring
    linarith
  have hUB : U' ≤ B := by
    have : U' ≤ (R' ^ 2 * ℓ) * U' :=
      le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hℓ')
    linarith
  have hMC : M / C' ≤ M := div_le_self hM hC
  refine ⟨?_, hS, hXS, by ring, hMC⟩
  have h1 : R' * ℓ * U' ≤ B ^ 3 := by
    rw [show B ^ 3 = B * B * B by ring]
    exact mul_le_mul (mul_le_mul hRB hℓB (by linarith) (by linarith)) hUB (by linarith)
      (by nlinarith)
  exact mul_le_mul h1 hMC (div_nonneg hM (by linarith)) (pow_nonneg (by linarith) 3)

/-- **Young's Lemma 2.4**: `H2(e)` bounds `Δ'`. -/
theorem deltaPrime_of_h2 {e : ℝ} (he : 1 ≤ e) (h : H2 e) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R U M : ℝ) (k : ℕ), 0 ≤ M →
      DeltaPrimeBound R k U M (C * ((R ^ 2 * k * U) ^ 3 * M) ^ η * ((R ^ 2 * k * U) ^ e + M)) := by
  unfold H2 HBound at h
  obtain ⟨C, hC0, hC⟩ := h η hη
  refine ⟨C, hC0, fun R U M k hM X' R' U' C' ℓ hX hR' hU' hC' hℓ hB hXC ↦ ?_⟩
  set B := R ^ 2 * k * U
  by_cases hM1 : M / C' < 1
  · exact youngBound_of_lt_one hM1
  push Not at hM1
  refine youngBound_mono (hC R' U' (M / C') ℓ hR' hℓ hU' hM1) ?_
  obtain ⟨ha, hS, hXS, hXM, hMC⟩ := deltaPrime_aux hX hR' hU' hC' hℓ hB hM
  have hB1 : 1 ≤ B := le_trans (by nlinarith) hXS
  rw [le_div_iff₀ (by linarith)]
  have h1 : (R' * ℓ * U' * (M / C')) ^ η ≤ (B ^ 3 * M) ^ η :=
    Real.rpow_le_rpow (by positivity) ha hη.le
  have h2 : X' * (R' ^ 2 * ℓ * U') ^ e ≤ B ^ e := by
    have : X' ≤ X' ^ e := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX he
    calc X' * (R' ^ 2 * ℓ * U') ^ e ≤ X' ^ e * (R' ^ 2 * ℓ * U') ^ e :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = (X' * (R' ^ 2 * ℓ * U')) ^ e := (Real.mul_rpow (by linarith) (by linarith)).symm
      _ ≤ B ^ e := Real.rpow_le_rpow (by positivity) hXS (by linarith)
  have h3 : X' * (M / C') ≤ M := by
    rw [hXM]; exact mul_le_of_le_one_right hM ((div_le_one (by linarith)).2 hXC)
  have hpos : 0 ≤ C * (R' * ℓ * U' * (M / C')) ^ η := by positivity
  calc C * (R' * ℓ * U' * (M / C')) ^ η * ((R' ^ 2 * ℓ * U') ^ e + M / C') * X'
      = C * (R' * ℓ * U' * (M / C')) ^ η * (X' * (R' ^ 2 * ℓ * U') ^ e + X' * (M / C')) := by
        ring
    _ ≤ C * (R' * ℓ * U' * (M / C')) ^ η * (B ^ e + M) :=
        mul_le_mul_of_nonneg_left (add_le_add h2 h3) hpos
    _ ≤ C * (B ^ 3 * M) ^ η * (B ^ e + M) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC0) (by positivity)

/-- **Young's Lemma 2.3**: `H1(e)` bounds `Δ'`. -/
theorem deltaPrime_of_h1 {e : ℝ} (he : 1 ≤ e) (h : H1 e) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R U M : ℝ) (k : ℕ), 0 ≤ M →
      DeltaPrimeBound R k U M (C * ((R ^ 2 * k * U) ^ 3 * M) ^ η * (R ^ 2 * k * U + M ^ e)) := by
  unfold H1 HBound at h
  obtain ⟨C, hC0, hC⟩ := h η hη
  refine ⟨C, hC0, fun R U M k hM X' R' U' C' ℓ hX hR' hU' hC' hℓ hB hXC ↦ ?_⟩
  set B := R ^ 2 * k * U
  by_cases hM1 : M / C' < 1
  · exact youngBound_of_lt_one hM1
  push Not at hM1
  refine youngBound_mono (hC R' U' (M / C') ℓ hR' hℓ hU' hM1) ?_
  obtain ⟨ha, hS, hXS, hXM, hMC⟩ := deltaPrime_aux hX hR' hU' hC' hℓ hB hM
  have hB1 : 1 ≤ B := le_trans (by nlinarith) hXS
  rw [le_div_iff₀ (by linarith)]
  have h1 : (R' * ℓ * U' * (M / C')) ^ η ≤ (B ^ 3 * M) ^ η :=
    Real.rpow_le_rpow (by positivity) ha hη.le
  have h3 : X' * (M / C') ^ e ≤ M ^ e := by
    rw [Real.div_rpow hM (by linarith)]
    have hCe : C' ≤ C' ^ e := by simpa using Real.rpow_le_rpow_of_exponent_le hC' he
    have hCe0 : 0 < C' ^ e := by positivity
    rw [mul_div_assoc', div_le_iff₀ hCe0]
    exact mul_le_mul (hXC.trans hCe) le_rfl (by positivity) (by positivity) |>.trans_eq
      (by ring)
  have hpos : 0 ≤ C * (R' * ℓ * U' * (M / C')) ^ η := by positivity
  calc C * (R' * ℓ * U' * (M / C')) ^ η * (R' ^ 2 * ℓ * U' + (M / C') ^ e) * X'
      = C * (R' * ℓ * U' * (M / C')) ^ η * (X' * (R' ^ 2 * ℓ * U') + X' * (M / C') ^ e) := by
        ring
    _ ≤ C * (R' * ℓ * U' * (M / C')) ^ η * (B + M ^ e) :=
        mul_le_mul_of_nonneg_left (add_le_add hXS h3) hpos
    _ ≤ C * (B ^ 3 * M) ^ η * (B + M ^ e) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC0) (by positivity)

end Young.Hybrid
