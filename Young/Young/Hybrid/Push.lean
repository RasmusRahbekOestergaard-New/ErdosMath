/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Iterate

/-!
# Pushing `Q` or `N` up by a given factor

For `η > 0` there are constants such that, for `X = QkTN` and `1 ≤ Y ≤ X`,
`Δ(Q, k, T, N) ≪_η sup Δ(Q', k, T, N)` over `Q' ∈ [QY, QY · K X^η]`
(`youngBound_push_Q`), and likewise for `N` (`youngBound_push_N`).
-/

open Finset Real

namespace Young.Hybrid

variable {Θ : ThetaSel}

theorem log_le_two_sqrt {y : ℝ} (hy : 0 < y) : log y ≤ 2 * √y := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy)
  have e : log y = 2 * log √y := by
    rw [← Real.log_rpow (Real.sqrt_pos.2 hy), show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.sq_sqrt hy.le]
  linarith

/-- The choice of `P = P₀ X^η` and of the number `m ≤ M₀` of steps. -/
theorem choose_P {η : ℝ} (hη : 0 < η) : ∃ P0 : ℝ, 2 ^ 20 ≤ P0 ∧ ∃ M0 : ℕ,
    ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y → Y ≤ X → ∃ m : ℕ, m ≤ M0 ∧ Y ≤ (P0 * X ^ η) ^ m ∧
      (P0 * X ^ η) ^ m ≤ Y * (P0 * X ^ η) ∧
      2 * (log X + 2 * log (X * (8 * (P0 * X ^ η)) ^ m)) + 1 ≤ (P0 * X ^ η - log X) / 2 := by
  set M0 : ℕ := ⌈1 / η⌉₊ with hM0
  set c : ℝ := (M0 : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hcη : c * η ≤ 1 + η := by
    have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / η)).le
    have h2 : c ≤ 1 / η + 1 := this
    calc c * η ≤ (1 / η + 1) * η := mul_le_mul_of_nonneg_right h2 hη.le
      _ = 1 + η := by field_simp
  set b : ℝ := (7 + 4 * (1 + η)) / η with hb
  have hb0 : 0 ≤ b := by positivity
  set P0 : ℝ := 2 ^ 20 + (32 * c + 32) ^ 2 + 4 * b + 48 * c + 8 with hP0
  have hP0ge : 2 ^ 20 ≤ P0 := by nlinarith
  refine ⟨P0, hP0ge, M0, fun X Y hX hY hYX ↦ ?_⟩
  have hXη : 1 ≤ X ^ η := Real.one_le_rpow hX hη.le
  set P := P0 * X ^ η with hP
  have hP1 : 2 ^ 20 ≤ P := by nlinarith
  have hPpos : 0 < P := by linarith
  set L := log X with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hX
  have hlogP : log P = log P0 + η * L := by
    rw [hP, Real.log_mul (by linarith) (by positivity), Real.log_rpow (by linarith)]
  have hlogP0 : 0 < log P0 := Real.log_pos (by linarith)
  have hlogPpos : 0 < log P := by rw [hlogP]; positivity
  have hlogY : log Y ≤ L := Real.log_le_log (by linarith) hYX
  have hlogY0 : 0 ≤ log Y := Real.log_nonneg hY
  set m : ℕ := ⌈log Y / log P⌉₊ with hm
  have hratio : log Y / log P ≤ 1 / η := by
    rw [div_le_div_iff₀ hlogPpos hη]
    rw [hlogP]; nlinarith
  have hmM : m ≤ M0 := Nat.ceil_mono hratio
  have hmc : (m : ℝ) ≤ c := by rw [hc]; exact_mod_cast hmM
  have hm1 : log Y / log P ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < log Y / log P + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlogPm : log (P ^ m) = m * log P := Real.log_pow _ _
  refine ⟨m, hmM, ?_, ?_, ?_⟩
  · rw [← Real.log_le_log_iff (by linarith) (by positivity), hlogPm]
    rwa [div_le_iff₀ hlogPpos] at hm1
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), hlogPm,
      Real.log_mul (show Y ≠ 0 by linarith) (show P ≠ 0 by linarith)]
    have := (lt_div_iff₀ hlogPpos).1 (show (m : ℝ) - 1 < log Y / log P by linarith)
    have e : ((m : ℝ) - 1) * log P = m * log P - log P := by ring
    linarith
  · have hlog8 : log 8 < 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
      have h2 : log 8 = 3 * log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    have hexp : log (X * (8 * P) ^ m) = L + m * (log 8 + log P0 + η * L) := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow,
        Real.log_mul (by norm_num) (by linarith), hlogP]
      ring
    rw [hexp]
    have hLX : L ≤ X ^ η / η := Real.log_le_rpow_div (by linarith) hη
    have hsq : 32 * c + 32 ≤ √P0 := by
      rw [Real.le_sqrt (by positivity) (by linarith)]
      rw [hP0]; linarith
    have hsqP0 : √P0 * √P0 = P0 := Real.mul_self_sqrt (by linarith)
    have hlogP0' : log P0 ≤ 2 * √P0 := log_le_two_sqrt (by linarith)
    have h1 : 4 * c * log P0 ≤ P0 / 4 := by
      have hs0 := Real.sqrt_nonneg P0
      have e1 : 4 * c * log P0 ≤ 4 * c * (2 * √P0) := mul_le_mul_of_nonneg_left hlogP0' (by positivity)
      have e2 : 8 * c * √P0 ≤ √P0 / 4 * √P0 := mul_le_mul_of_nonneg_right (by linarith) hs0
      nlinarith
    have h2 : (6.5 + 4 * (1 + η)) * L ≤ b * X ^ η := by
      have hηL : L * η ≤ X ^ η := (le_div_iff₀ hη).1 hLX
      have k1 : (6.5 + 4 * (1 + η)) * L ≤ (7 + 4 * (1 + η)) * L := by nlinarith
      have k2 : (7 + 4 * (1 + η)) * L = (7 + 4 * (1 + η)) / η * (L * η) := by
        field_simp
      have k3 : (7 + 4 * (1 + η)) / η * (L * η) ≤ b * X ^ η :=
        mul_le_mul_of_nonneg_left hηL hb0
      linarith
    have h3 : (m : ℝ) * (log 8 + log P0 + η * L) ≤ c * (3 + log P0) + (1 + η) * L := by
      have k1 : (m : ℝ) * η ≤ 1 + η := (mul_le_mul_of_nonneg_right hmc hη.le).trans hcη
      have k2 : (m : ℝ) * (log 8 + log P0) ≤ c * (3 + log P0) :=
        mul_le_mul hmc (by linarith) (by linarith [Real.log_nonneg (show (1:ℝ) ≤ 8 by norm_num)]) hc0
      have k3 : (m : ℝ) * η * L ≤ (1 + η) * L := mul_le_mul_of_nonneg_right k1 hL0
      have e : (m : ℝ) * (log 8 + log P0 + η * L) =
          (m : ℝ) * (log 8 + log P0) + (m : ℝ) * η * L := by ring
      linarith
    have hP0b : 4 * b + 48 * c + 8 ≤ P0 := by
      rw [hP0]; linarith [sq_nonneg (32 * c + 32)]
    have h5 : b * X ^ η + 12 * c + 4 * c * log P0 + 1 ≤ P0 * X ^ η / 2 := by
      have k : (P0 / 2 - b) * 1 ≤ (P0 / 2 - b) * X ^ η :=
        mul_le_mul_of_nonneg_left hXη (by linarith)
      have e : (P0 / 2 - b) * X ^ η = P0 * X ^ η / 2 - b * X ^ η := by ring
      linarith
    have e2 : (6.5 + 4 * (1 + η)) * L = 6.5 * L + 4 * ((1 + η) * L) := by ring
    linarith

theorem le_prod_facts {Q T N : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T) (hN : 1 ≤ N) :
    1 ≤ Q * k * T * N ∧ Q ≤ Q * k * T * N ∧ (k : ℝ) ≤ Q * k * T * N ∧ T ≤ Q * k * T * N ∧
      N ≤ Q * k * T * N := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 ≤ Q * k := one_le_mul_of_one_le_of_one_le hQ hk'
  have h2 : 1 ≤ Q * k * T := one_le_mul_of_one_le_of_one_le h1 hT
  refine ⟨one_le_mul_of_one_le_of_one_le h2 hN, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hk' (by linarith : (0 : ℝ) ≤ Q)]
  · nlinarith [mul_le_mul_of_nonneg_left hQ (by linarith : (0 : ℝ) ≤ k)]
  · nlinarith
  · nlinarith

/-- **Pushing `Q` up** by a factor `Y ≤ X⁴`, `X = QkTN`, at the cost of a constant and of a
window of size `K (X⁴)^η`. -/
theorem youngBound_push_Q {η : ℝ} (hη : 0 < η) : ∃ K C₀ : ℝ, 0 < K ∧ 0 < C₀ ∧
    ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N → ∀ Y : ℝ, 1 ≤ Y →
      Y ≤ (Q * k * T * N) ^ 4 → ∀ D : ℝ, 0 ≤ D →
        (∀ Q', Q * Y ≤ Q' → Q' ≤ Q * Y * (K * ((Q * k * T * N) ^ 4) ^ η) → YoungBound Θ Q' k T N D) →
          YoungBound Θ Q k T N (C₀ * D) := by
  obtain ⟨P0, hP0, M0, hch⟩ := choose_P hη
  refine ⟨8 ^ M0 * P0, 4 ^ M0, by positivity, by positivity, ?_⟩
  intro Q T N k hQ hk hT hN Y hY hYX D hD h
  obtain ⟨hX1, hQX, hkX, -, hNX⟩ := le_prod_facts hQ hk hT hN
  have hX4 : Q * k * T * N ≤ (Q * k * T * N) ^ 4 := le_self_pow₀ hX1 (by norm_num)
  have hQX := hQX.trans hX4
  have hkX := hkX.trans hX4
  have hNX := hNX.trans hX4
  have hX1 : 1 ≤ (Q * k * T * N) ^ 4 := one_le_pow₀ hX1
  set X := (Q * k * T * N) ^ 4
  obtain ⟨m, hmM, hYP, hPY, hcard⟩ := hch X Y hX1 hY hYX
  have hXη : 1 ≤ X ^ η := Real.one_le_rpow hX1 hη.le
  set P := P0 * X ^ η
  have hP : 2 ^ 20 ≤ P := by nlinarith
  have h4 : (4 : ℝ) ^ m ≤ 4 ^ M0 := pow_le_pow_right₀ (by norm_num) hmM
  refine youngBound_mono (youngBound_iterate_Q hk hT hN hP hD m Q hQ ?_ fun Q' h1 h2 ↦ h Q' ?_ ?_)
    (mul_le_mul_of_nonneg_right h4 hD)
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have a1 : Real.log N ≤ Real.log X := Real.log_le_log (by linarith) hNX
    have a2 : Real.log k ≤ Real.log X := Real.log_le_log (by linarith) hkX
    have a3 : Real.log (Q * (8 * P) ^ m) ≤ Real.log (X * (8 * P) ^ m) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hQX (by positivity))
    linarith
  · exact le_trans (mul_le_mul_of_nonneg_left hYP (by linarith)) h1
  · refine h2.trans ?_
    rw [mul_pow]
    have h8 : (8 : ℝ) ^ m ≤ 8 ^ M0 := pow_le_pow_right₀ (by norm_num) hmM
    have : (8 : ℝ) ^ m * P ^ m ≤ 8 ^ M0 * (Y * P) :=
      mul_le_mul h8 hPY (by positivity) (by positivity)
    calc Q * (8 ^ m * P ^ m) ≤ Q * (8 ^ M0 * (Y * P)) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = Q * Y * (8 ^ M0 * P0 * X ^ η) := by ring

/-- **Pushing `N` up** by a factor `Y ≤ X⁴`, `X = QkTN`. -/
theorem youngBound_push_N {η : ℝ} (hη : 0 < η) : ∃ K C₀ : ℝ, 0 < K ∧ 0 < C₀ ∧
    ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N → ∀ Y : ℝ, 1 ≤ Y →
      Y ≤ (Q * k * T * N) ^ 4 → ∀ D : ℝ, 0 ≤ D →
        (∀ N', N * Y ≤ N' → N' ≤ N * Y * (K * ((Q * k * T * N) ^ 4) ^ η) → YoungBound Θ Q k T N' D) →
          YoungBound Θ Q k T N (C₀ * D) := by
  obtain ⟨P0, hP0, M0, hch⟩ := choose_P hη
  refine ⟨8 ^ M0 * P0, 4 ^ M0, by positivity, by positivity, ?_⟩
  intro Q T N k hQ hk hT hN Y hY hYX D hD h
  obtain ⟨hX1, hQX, hkX, -, hNX⟩ := le_prod_facts hQ hk hT hN
  have hX4 : Q * k * T * N ≤ (Q * k * T * N) ^ 4 := le_self_pow₀ hX1 (by norm_num)
  have hQX := hQX.trans hX4
  have hkX := hkX.trans hX4
  have hNX := hNX.trans hX4
  have hX1 : 1 ≤ (Q * k * T * N) ^ 4 := one_le_pow₀ hX1
  set X := (Q * k * T * N) ^ 4
  obtain ⟨m, hmM, hYP, hPY, hcard⟩ := hch X Y hX1 hY hYX
  have hXη : 1 ≤ X ^ η := Real.one_le_rpow hX1 hη.le
  set P := P0 * X ^ η
  have hP : 2 ^ 20 ≤ P := by nlinarith
  have h4 : (4 : ℝ) ^ m ≤ 4 ^ M0 := pow_le_pow_right₀ (by norm_num) hmM
  refine youngBound_mono (youngBound_iterate_N hQ hk hT hP hD m N hN ?_ fun N' h1 h2 ↦ h N' ?_ ?_)
    (mul_le_mul_of_nonneg_right h4 hD)
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have a1 : Real.log Q ≤ Real.log X := Real.log_le_log (by linarith) hQX
    have a2 : Real.log k ≤ Real.log X := Real.log_le_log (by linarith) hkX
    have a3 : Real.log (N * (8 * P) ^ m) ≤ Real.log (X * (8 * P) ^ m) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hNX (by positivity))
    linarith
  · exact le_trans (mul_le_mul_of_nonneg_left hYP (by linarith)) h1
  · refine h2.trans ?_
    rw [mul_pow]
    have h8 : (8 : ℝ) ^ m ≤ 8 ^ M0 := pow_le_pow_right₀ (by norm_num) hmM
    have : (8 : ℝ) ^ m * P ^ m ≤ 8 ^ M0 * (Y * P) :=
      mul_le_mul h8 hPY (by positivity) (by positivity)
    calc N * (8 ^ m * P ^ m) ≤ N * (8 ^ M0 * (Y * P)) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = N * Y * (8 ^ M0 * P0 * X ^ η) := by ring

end Young.Hybrid
