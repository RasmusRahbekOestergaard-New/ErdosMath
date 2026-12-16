/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Thm16Main

/-!
# Theorem 1.6: the shifted terms with the parameters of the assembly

`shiftBound` (the bound for `O₊′`) is `≪ Z^{40η} (Q²kT/N) D + Z^{41}/Vⁿ`, and the shifted part of
`S_{≤Y}` is `≪ Z^{9η} D`, where `Z = QkTN`.
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid

theorem pow_clog_le_two_mul {M : ℕ} (hM : 1 ≤ M) : 2 ^ Nat.clog 2 M ≤ 2 * M := by
  rcases Nat.eq_or_lt_of_le hM with rfl | hM2
  · simp
  · have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hM2
    have hc : 1 ≤ Nat.clog 2 M := Nat.clog_pos (by norm_num) hM2
    have : 2 ^ Nat.clog 2 M = 2 * 2 ^ (Nat.clog 2 M).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hc).symm
    rw [this]; omega

/-- `x^η ≤ c Z^{mη}` from `x ≤ c Z^m`, for `c ≥ 1` and `η ≤ 1`. -/
theorem rpow_le_const_pow_mul {x Z η c : ℝ} (m : ℕ) (hx : 0 ≤ x) (hZ : 1 ≤ Z) (hc : 1 ≤ c)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (h : x ≤ c * Z ^ m) : x ^ η ≤ c * Z ^ ((m : ℝ) * η) := by
  calc x ^ η ≤ (c * Z ^ m) ^ η := Real.rpow_le_rpow hx h hη
    _ = c ^ η * (Z ^ m) ^ η := Real.mul_rpow (by linarith) (by positivity)
    _ ≤ c * Z ^ ((m : ℝ) * η) := by
        rw [← Real.rpow_natCast Z m, ← Real.rpow_mul (by linarith)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hc hη1) (by positivity)

set_option maxHeartbeats 800000 in
/-- **`shiftBound` with the assembly parameters.** -/
theorem shiftBound_le {Cn Cf Kp Cd Cs Cm η Q T N Bw D Lam V K₄ : ℝ} {k n B J M : ℕ}
    (hCn : 0 ≤ Cn) (hCf : 0 ≤ Cf) (hKp : 0 ≤ Kp) (hCd : 0 ≤ Cd) (hCs : 0 ≤ Cs) (hCm : 0 ≤ Cm)
    (hBw : 0 ≤ Bw) (hK₄ : 1 ≤ K₄) (hη : 0 < η) (hη1 : η ≤ 1)
    (hcl : ∀ M : ℕ, 1 ≤ M → ((Nat.clog 2 M + 1 : ℕ) : ℝ) ≤ K₄ * (M : ℝ) ^ η)
    (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T) (hN : 1 ≤ N) (hD : 0 ≤ D)
    (hV : V = (Q * k * T * N) ^ η) (hLam : Lam = V / T)
    (hJM : J = Nat.clog 2 M) (hM1 : 1 ≤ M) (hMZ : (M : ℝ) ≤ 9 * (Q * k * T * N) ^ 3)
    (hB1 : 1 ≤ B) (hBZ : (B : ℝ) ≤ 146 * (Q * k * T * N) ^ 3) :
    shiftBound Cn Cf Kp Cd Cs Cm η n T Bw Q k N B J Lam D ≤
      (Cd * (2 * K₄ * 9) * (Cs * 146) * (2 * K₄)) * Cm *
        ((Cn * (K₄ * 146) * 146 * 36 ^ 3 * Bw) * ((Q * k * T * N) ^ (40 * η) *
            (Q ^ 2 * k * T / N * D)) +
          (2 * Kp * Cf * 146 ^ 5) * ((Q * k * T * N) ^ 41 / V ^ n)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hZ1, hQZ, hkZ, hTZ, hNZ⟩ := le_prod_facts hQ hk hT hN
  set Z := Q * k * T * N with hZ
  have hZ0 : 0 < Z := by linarith
  have hB1' : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hV0 : 0 < V := by rw [hV]; positivity
  have hfl : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le (by linarith)
  have hfl0 : (0 : ℝ) ≤ ⌊N⌋₊ := by positivity
  have hN2 : (1 : ℕ) ≤ ⌊N⌋₊ * ⌊N⌋₊ := by
    have : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by simpa using hN)
    exact Nat.mul_le_mul this this
  have hNN : ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) ≤ Z ^ 2 := by
    push_cast
    calc (⌊N⌋₊ : ℝ) * ⌊N⌋₊ ≤ N * N := mul_le_mul hfl hfl hfl0 (by linarith)
      _ ≤ Z ^ 2 := by rw [sq]; exact mul_le_mul hNZ hNZ (by linarith) (by linarith)
  -- the factors
  have a1 : ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) ^ η ≤ Z ^ ((2 : ℕ) * η) :=
    rpow_le_pow_mul 2 (by positivity) hZ1 hη.le hNN
  have a2 : ((J + 2 : ℕ) : ℝ) ≤ 2 * K₄ * 9 * Z ^ ((3 : ℕ) * η) := by
    have h1 := hcl M hM1
    rw [← hJM] at h1
    have h2 : (M : ℝ) ^ η ≤ 9 * Z ^ ((3 : ℕ) * η) :=
      rpow_le_const_pow_mul 3 (by positivity) hZ1 (by norm_num) hη.le hη1 hMZ
    have h3 : ((J + 2 : ℕ) : ℝ) ≤ 2 * ((J + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc ((J + 2 : ℕ) : ℝ) ≤ 2 * (K₄ * (M : ℝ) ^ η) := h3.trans (by linarith)
      _ ≤ 2 * (K₄ * (9 * Z ^ ((3 : ℕ) * η))) := by gcongr
      _ = 2 * K₄ * 9 * Z ^ ((3 : ℕ) * η) := by ring
  have a3 : (B : ℝ) ^ η ≤ 146 * Z ^ ((3 : ℕ) * η) :=
    rpow_le_const_pow_mul 3 (by positivity) hZ1 (by norm_num) hη.le hη1 hBZ
  have a4 : ((k * (⌊N⌋₊ * ⌊N⌋₊) : ℕ) : ℝ) ^ η ≤ Z ^ ((3 : ℕ) * η) := by
    refine rpow_le_pow_mul 3 (by positivity) hZ1 hη.le ?_
    rw [Nat.cast_mul]
    calc (k : ℝ) * ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) ≤ Z * Z ^ 2 :=
          mul_le_mul hkZ hNN (by positivity) (by linarith)
      _ = Z ^ 3 := by ring
  have a5 : ((Nat.clog 2 (⌊N⌋₊ * ⌊N⌋₊) + 2 : ℕ) : ℝ) ≤ 2 * K₄ * Z ^ ((2 : ℕ) * η) := by
    have h1 := hcl _ hN2
    have h3 : ((Nat.clog 2 (⌊N⌋₊ * ⌊N⌋₊) + 2 : ℕ) : ℝ) ≤
        2 * ((Nat.clog 2 (⌊N⌋₊ * ⌊N⌋₊) + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc _ ≤ 2 * (K₄ * ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) ^ η) := h3.trans (by linarith)
      _ ≤ 2 * (K₄ * Z ^ ((2 : ℕ) * η)) := by gcongr
      _ = 2 * K₄ * Z ^ ((2 : ℕ) * η) := by ring
  have a6 : ((Nat.clog 2 B + 1 : ℕ) : ℝ) ≤ K₄ * 146 * Z ^ ((3 : ℕ) * η) := by
    calc ((Nat.clog 2 B + 1 : ℕ) : ℝ) ≤ K₄ * (B : ℝ) ^ η := hcl B hB1
      _ ≤ K₄ * (146 * Z ^ ((3 : ℕ) * η)) := by gcongr
      _ = K₄ * 146 * Z ^ ((3 : ℕ) * η) := by ring
  have a7 : ((⌊N⌋₊ * ⌊N⌋₊ * k * B : ℕ) : ℝ) ^ η ≤ 146 * Z ^ ((6 : ℕ) * η) := by
    refine rpow_le_const_pow_mul 6 (by positivity) hZ1 (by norm_num) hη.le hη1 ?_
    rw [Nat.cast_mul, Nat.cast_mul]
    calc ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) * k * B ≤ Z ^ 2 * Z * (146 * Z ^ 3) := by gcongr
      _ = 146 * Z ^ 6 := by ring
  have a8 : ((2 : ℝ) ^ (J + 1)) ^ (3 * η) ≤ 36 ^ 3 * Z ^ ((9 : ℕ) * η) := by
    have h2J : ((2 : ℝ) ^ (J + 1)) ≤ 36 * Z ^ 3 := by
      have := pow_clog_le_two_mul hM1
      rw [← hJM] at this
      have h' : ((2 ^ J : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      rw [pow_succ]
      nlinarith
    have h3 : ((2 : ℝ) ^ (J + 1)) ^ (3 : ℝ) ≤ 36 ^ 3 * Z ^ 9 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc ((2 : ℝ) ^ (J + 1)) ^ 3 ≤ (36 * Z ^ 3) ^ 3 := by gcongr
        _ = 36 ^ 3 * Z ^ 9 := by ring
    rw [show 3 * η = 3 * η by ring, Real.rpow_mul (by positivity)]
    exact rpow_le_const_pow_mul 9 (by positivity) hZ1 (by norm_num) hη.le hη1 h3
  have a9 : ((k : ℝ) * N) ^ (3 * η) ≤ Z ^ ((3 : ℕ) * η) := by
    calc ((k : ℝ) * N) ^ (3 * η) ≤ Z ^ (3 * η) :=
          Real.rpow_le_rpow (by positivity) (kN_le hQ (by linarith) hT (by linarith)) (by positivity)
      _ = Z ^ ((3 : ℕ) * η) := by norm_num
  have a10 : N ^ η ≤ Z ^ η := Real.rpow_le_rpow (by linarith) hNZ hη.le
  -- the far factor
  have hTL : T ^ n * Lam ^ n = V ^ n := by rw [← mul_pow, hLam]; field_simp
  have hfar : (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * N ^ 4)) *
      (Cf * T / T ^ n / Lam ^ n) * N ^ 2 ≤ (2 * Kp * Cf * 146 ^ 5) * (Z ^ 27 / V ^ n) := by
    rw [div_div, hTL]
    have hA := card_allPrim_le B
    have h1 : 1 + k * B * B * Q ≤ 2 * (k * B * B * Q) := by
      have : (1 : ℝ) ≤ k * B * B * Q := by
        have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hk' hB1') hB1') hQ
        exact this
      linarith
    have hpoly : Q * k * (k * B * B * Q) * B * (k * N ^ 4) * T * N ^ 2 * (B : ℝ) ^ 2 ≤
        146 ^ 5 * Z ^ 27 := by
      have e : Q * k * (k * B * B * Q) * B * (k * N ^ 4) * T * N ^ 2 * (B : ℝ) ^ 2 =
          (Q * k * T * N) * (Q * k * N) * (k * N ^ 4) * (B : ℝ) ^ 5 := by ring
      rw [e]
      have hB5 : (B : ℝ) ^ 5 ≤ (146 * Z ^ 3) ^ 5 := pow_le_pow_left₀ (by positivity) hBZ 5
      have hQkN : Q * k * N ≤ Z ^ 3 := by
        calc Q * k * N ≤ Z * Z * Z := by gcongr
          _ = Z ^ 3 := by ring
      have hkN4 : (k : ℝ) * N ^ 4 ≤ Z ^ 5 := by
        calc (k : ℝ) * N ^ 4 ≤ Z * Z ^ 4 := by gcongr
          _ = Z ^ 5 := by ring
      calc Z * (Q * k * N) * (k * N ^ 4) * (B : ℝ) ^ 5 ≤ Z * Z ^ 3 * Z ^ 5 * (146 * Z ^ 3) ^ 5 := by
            gcongr
        _ = 146 ^ 5 * Z ^ 24 := by ring
        _ ≤ 146 ^ 5 * Z ^ 27 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ1 (by norm_num)) (by norm_num)
    have hVn : 0 < V ^ n := by positivity
    calc (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * N ^ 4)) *
          (Cf * T / V ^ n) * N ^ 2
        ≤ (B : ℝ) ^ 2 * (Kp * (Q * k) * (2 * (k * B * B * Q)) * B * (k * N ^ 4)) *
          (Cf * T / V ^ n) * N ^ 2 := by gcongr
      _ = 2 * Kp * Cf * (Q * k * (k * B * B * Q) * B * (k * N ^ 4) * T * N ^ 2 * (B : ℝ) ^ 2) /
          V ^ n := by field_simp
      _ ≤ 2 * Kp * Cf * (146 ^ 5 * Z ^ 27) / V ^ n := by gcongr
      _ = (2 * Kp * Cf * 146 ^ 5) * (Z ^ 27 / V ^ n) := by ring
  unfold shiftBound
  set c1 := Cd * (2 * K₄ * 9) * (Cs * 146) * (2 * K₄) with hc1
  set c2 := Cn * (K₄ * 146) * 146 * 36 ^ 3 * Bw with hc2
  set c3 := 2 * Kp * Cf * 146 ^ 5 with hc3
  set X := Q ^ 2 * k * T / N * D with hX
  have hX0 : 0 ≤ X := by positivity
  have F1 : Cd * ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) ^ η * ((J + 2 : ℕ) : ℝ) *
      (Cs * (B : ℝ) ^ η * ((k * (⌊N⌋₊ * ⌊N⌋₊) : ℕ) : ℝ) ^ η) *
      ((Nat.clog 2 (⌊N⌋₊ * ⌊N⌋₊) + 2 : ℕ) : ℝ) ≤ c1 * Z ^ (13 * η) := by
    calc _ ≤ Cd * Z ^ ((2 : ℕ) * η) * (2 * K₄ * 9 * Z ^ ((3 : ℕ) * η)) *
          (Cs * (146 * Z ^ ((3 : ℕ) * η)) * Z ^ ((3 : ℕ) * η)) * (2 * K₄ * Z ^ ((2 : ℕ) * η)) := by
          gcongr
      _ = c1 * Z ^ (13 * η) := by
          rw [show (13 * η) = (2 : ℕ) * η + (3 : ℕ) * η + (3 : ℕ) * η + (3 : ℕ) * η + (2 : ℕ) * η by
            push_cast; ring, Real.rpow_add hZ0, Real.rpow_add hZ0, Real.rpow_add hZ0,
            Real.rpow_add hZ0, hc1]
          ring
  have F2 : Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) * ((⌊N⌋₊ * ⌊N⌋₊ * k * B : ℕ) : ℝ) ^ η *
      ((2 : ℝ) ^ (J + 1)) ^ (3 * η) * ((k : ℝ) * N) ^ (3 * η) * Bw * (Q ^ 2 * k * T * D / N) ≤
      c2 * Z ^ (21 * η) * X := by
    have e : Q ^ 2 * k * T * D / N = X := by rw [hX]; ring
    rw [e]
    calc _ ≤ Cn * (K₄ * 146 * Z ^ ((3 : ℕ) * η)) * (146 * Z ^ ((6 : ℕ) * η)) *
          (36 ^ 3 * Z ^ ((9 : ℕ) * η)) * Z ^ ((3 : ℕ) * η) * Bw * X := by gcongr
      _ = c2 * Z ^ (21 * η) * X := by
          rw [show (21 * η) = (3 : ℕ) * η + (6 : ℕ) * η + (9 : ℕ) * η + (3 : ℕ) * η by
            push_cast; ring, Real.rpow_add hZ0, Real.rpow_add hZ0, Real.rpow_add hZ0, hc2]
          ring
  have F4 : Cm * N ^ η ≤ Cm * Z ^ η := by gcongr
  have hc1' : 0 ≤ c1 := by positivity
  have hc2' : 0 ≤ c2 := by positivity
  have hc3' : 0 ≤ c3 := by positivity
  have h14 : Z ^ (14 * η) ≤ Z ^ 14 := by
    calc Z ^ (14 * η) ≤ Z ^ ((14 : ℕ) : ℝ) := rpow_mono_exp hZ1 (by push_cast; linarith)
      _ = Z ^ 14 := Real.rpow_natCast Z 14
  have hLam0 : 0 < Lam := by rw [hLam]; positivity
  have hT0 : 0 < T := by linarith
  calc _ ≤ (c1 * Z ^ (13 * η)) * (c2 * Z ^ (21 * η) * X + c3 * (Z ^ 27 / V ^ n)) *
        (Cm * Z ^ η) := by
        gcongr
    _ = c1 * Cm * (c2 * (Z ^ (13 * η) * Z ^ (21 * η) * Z ^ η) * X +
          c3 * ((Z ^ (13 * η) * Z ^ η) * Z ^ 27 / V ^ n)) := by ring
    _ = c1 * Cm * (c2 * Z ^ (35 * η) * X + c3 * (Z ^ (14 * η) * Z ^ 27 / V ^ n)) := by
        rw [← Real.rpow_add hZ0, ← Real.rpow_add hZ0, ← Real.rpow_add hZ0]
        congr 4 <;> ring_nf
    _ ≤ c1 * Cm * (c2 * Z ^ (40 * η) * X + c3 * (Z ^ 14 * Z ^ 27 / V ^ n)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (rpow_mono_exp hZ1 (by linarith)) hc2') hX0)
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h14
            (by positivity)) (by positivity)) hc3')) (by positivity)
    _ = c1 * Cm * (c2 * (Z ^ (40 * η) * X) + c3 * (Z ^ 41 / V ^ n)) := by ring

end Young.Hybrid
