/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Bootstrap

/-!
# Young's Propositions 2.5 and 2.6

* `h1_of_h2` (Proposition 2.6): Theorem 1.6 and `H2(e)` give `H1(2 - 1/e)`.
* `h2_of_h1` (Proposition 2.5): Theorem 1.5 and `H1(e)` give `H2(2 - 1/e)`.

In each, the main case (`Q²kT ≥ N^{2-1/e}`, resp. `N ≥ (Q²kT)^{2-1/e}`) is the theorem with
`Δ̄'` bounded by Lemma 2.4 (resp. 2.3); the other case is reduced to it by pushing `Q`
(resp. `N`) up with Lemma 2.2 (resp. 2.1).
-/

open Finset Real

namespace Young.Hybrid

variable {Θ : ThetaSel}

theorem pow_rpow_comm' {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (η : ℝ) : (x ^ n) ^ η = (x ^ η) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_mul hx,
    mul_comm]

theorem rpow_le_sq_of_le {x y e : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ y) (he0 : 0 ≤ e)
    (he2 : e ≤ 2) : x ^ e ≤ y ^ 2 := by
  calc x ^ e ≤ y ^ e := Real.rpow_le_rpow hx hxy he0
    _ ≤ y ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy he2
    _ = y ^ 2 := Real.rpow_two y

/-- `(V^n)^η ≤ V` when `nη ≤ 1` and `V ≥ 1`. -/
theorem pow_rpow_le_self {V η : ℝ} (hV : 1 ≤ V) (hη : 0 ≤ η) {n : ℕ} (hn : n * η ≤ 1) :
    (V ^ n) ^ η ≤ V := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  calc V ^ ((n : ℝ) * η) ≤ V ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV hn
    _ = V := Real.rpow_one V

/-- `(x^{1/e})^e = x`. -/
theorem rpow_inv_rpow' {x e : ℝ} (hx : 0 ≤ x) (he : 0 < e) : (x ^ (1 / e)) ^ e = x := by
  rw [← Real.rpow_mul hx, one_div, inv_mul_cancel₀ he.ne', Real.rpow_one]

/-- `x^{2 - 1/e} = x² / x^{1/e}`. -/
theorem rpow_two_sub {x e : ℝ} (hx : 0 < x) : x ^ (2 - 1 / e) = x ^ 2 / x ^ (1 / e) := by
  rw [Real.rpow_sub hx, Real.rpow_two]

/-! ### Proposition 2.6 -/

/-- The main case of Proposition 2.6: `N² ≤ Q²kT N^{1/e}`, i.e. `N^{2-1/e} ≤ Q²kT`. -/
theorem h1_caseI (T16 : Theorem16' Θ) {e : ℝ} (he1 : 1 ≤ e) (he2 : e ≤ 2) (h : H2 allΘ e) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N →
      N ^ 2 ≤ Q ^ 2 * k * T * N ^ (1 / e) →
        YoungBound Θ Q k T N (C * (Q * k * T * N) ^ ε * (Q ^ 2 * k * T)) := by
  intro ε hε
  set η := min (ε / 27) (1 / 30) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη27 : 27 * η ≤ ε := by have := min_le_left (ε / 27) (1 / 30); linarith
  have hη30 : 30 * η ≤ 1 := by have := min_le_right (ε / 27) (1 / 30); linarith
  obtain ⟨C16, hC16, hT16⟩ := T16 η hη
  obtain ⟨C2, hC2, hDP⟩ := deltaPrime_of_h2 he1 h hη
  refine ⟨C16 * (1 + 2 * C2), by positivity, fun Q T N k hQ hk hT hN hcase ↦ ?_⟩
  obtain ⟨hX1, hQX, hkX, hTX, hNX⟩ := le_prod_facts hQ hk hT hN
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set A := Q ^ 2 * k * T with hAdef
  set X := Q * k * T * N with hXdef
  have hA : 1 ≤ A := by
    have := one_le_pow₀ (n := 2) hQ
    have := one_le_mul_of_one_le_of_one_le this hk'
    exact one_le_mul_of_one_le_of_one_le this hT
  have he0 : 0 < e := by linarith
  have hNe : N ^ (1 / e) ≤ N := by
    calc N ^ (1 / e) ≤ N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN (by rw [div_le_one he0]; exact he1)
      _ = N := Real.rpow_one N
  have hNA : N ≤ A := by nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ N by linarith) (1 / e)]
  -- the hypothesis of Theorem 1.6
  have hcond : N ≤ A := hNA
  set Qs := N / (k * Q * T) with hQs
  have hQs0 : 0 ≤ Qs := by positivity
  set W := (Qs ^ 2 * k * T * N) ^ η with hW
  have hW0 : 0 ≤ W := by positivity
  set V := X ^ η with hV
  have hV1 : 1 ≤ V := Real.one_le_rpow hX1 hη.le
  have hQsA : Qs ^ 2 * k * T = N ^ 2 / A := by
    rw [hQs, hAdef]; field_simp
  have hWV : W ≤ V ^ 3 := by
    rw [hW, hV, ← pow_rpow_comm' (by linarith)]
    refine Real.rpow_le_rpow (by positivity) ?_ hη.le
    rw [hQsA]
    have h1 : N ^ 2 / A * N ≤ N ^ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith [pow_pos (by linarith : (0:ℝ) < N) 3]
    exact h1.trans (pow_le_pow_left₀ (by linarith) hNX 3)
  set B := Qs ^ 2 * k * T * W ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  have hBeq : B = N ^ 2 / A * W ^ 3 := by rw [hB, hQsA]
  set Dw := C2 * (B ^ 3 * (N * W)) ^ η * (B ^ e + N * W) with hDw
  -- the window bound
  have hbar : DeltaPrimeBarBound η Qs k T N Dw := by
    intro R U M hR1 hR2 hU1 hU2 hM1 hM2
    refine deltaPrimeBound_mono (hDP R U M k (by linarith)) ?_
    have hRk : R ^ 2 * k * U ≤ B := by
      have hR : R ^ 2 ≤ (Qs * W) ^ 2 := pow_le_pow_left₀ (by linarith) hR2 2
      calc R ^ 2 * k * U ≤ (Qs * W) ^ 2 * k * (T * W) := by gcongr; linarith
        _ = B := by rw [hB]; ring
    have hRk0 : 0 ≤ R ^ 2 * k * U := by
      have : 0 ≤ U := by linarith
      positivity
    have hM0 : 0 ≤ M := by linarith
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (mul_le_mul (pow_le_pow_left₀ hRk0 hRk 3) hM2 hM0 (by positivity)) hη.le) hC2)
      (add_le_add (Real.rpow_le_rpow hRk0 hRk (by linarith)) hM2) (by positivity)
      (by positivity)
  have hY := hT16 Q T N k hQ hk hT hN hcond Dw (by positivity) hbar
  refine youngBound_mono hY ?_
  -- the arithmetic
  have hN2A : N ^ 2 / A ≤ N ^ (1 / e) := by
    rw [div_le_iff₀ (by linarith)]; linarith [mul_comm A (N ^ (1 / e))]
  have hBe : B ^ e ≤ N * V ^ 18 := by
    rw [hBeq, Real.mul_rpow (by positivity) (by positivity)]
    have h1 : (N ^ 2 / A) ^ e ≤ N := by
      calc (N ^ 2 / A) ^ e ≤ (N ^ (1 / e)) ^ e :=
            Real.rpow_le_rpow (by positivity) hN2A (by linarith)
        _ = N := rpow_inv_rpow' (by linarith) he0
    have h2 : (W ^ 3) ^ e ≤ (V ^ 9) ^ 2 :=
      rpow_le_sq_of_le (by positivity) (by
        calc W ^ 3 ≤ (V ^ 3) ^ 3 := pow_le_pow_left₀ hW0 hWV 3
          _ = V ^ 9 := by ring) (one_le_pow₀ hV1) (by linarith) he2
    calc (N ^ 2 / A) ^ e * (W ^ 3) ^ e ≤ N * (V ^ 9) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by linarith)
      _ = N * V ^ 18 := by ring
  have hBle : B ≤ N ^ 2 * V ^ 9 := by
    rw [hBeq]
    have h1 : N ^ 2 / A ≤ N ^ 2 := div_le_self (by positivity) hA
    calc N ^ 2 / A * W ^ 3 ≤ N ^ 2 * (V ^ 3) ^ 3 :=
          mul_le_mul h1 (pow_le_pow_left₀ hW0 hWV 3) (by positivity) (by positivity)
      _ = N ^ 2 * V ^ 9 := by ring
  have hpowη : (B ^ 3 * (N * W)) ^ η ≤ V ^ 8 := by
    have h1 : B ^ 3 * (N * W) ≤ X ^ 7 * V ^ 30 := by
      calc B ^ 3 * (N * W) ≤ (N ^ 2 * V ^ 9) ^ 3 * (N * V ^ 3) :=
            mul_le_mul (pow_le_pow_left₀ hB0 hBle 3) (mul_le_mul_of_nonneg_left hWV
              (by linarith)) (by positivity) (by positivity)
        _ = N ^ 7 * V ^ 30 := by ring
        _ ≤ X ^ 7 * V ^ 30 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by linarith) hNX 7) (by positivity)
    calc (B ^ 3 * (N * W)) ^ η ≤ (X ^ 7 * V ^ 30) ^ η :=
          Real.rpow_le_rpow (by positivity) h1 hη.le
      _ = (X ^ 7) ^ η * (V ^ 30) ^ η := Real.mul_rpow (by positivity) (by positivity)
      _ = V ^ 7 * (V ^ 30) ^ η := by rw [pow_rpow_comm' (by linarith)]
      _ ≤ V ^ 7 * V := mul_le_mul_of_nonneg_left
          (pow_rpow_le_self hV1 hη.le (by push_cast; linarith)) (by positivity)
      _ = V ^ 8 := by ring
  have hNW : N * W ≤ N * V ^ 18 := by
    refine mul_le_mul_of_nonneg_left (hWV.trans ?_) (by linarith)
    exact pow_le_pow_right₀ hV1 (by norm_num)
  have hDw : A / N * Dw ≤ 2 * C2 * V ^ 26 * A := by
    have hAN : 0 ≤ A / N := by positivity
    have h1 : A / N * (B ^ e + N * W) ≤ 2 * A * V ^ 18 := by
      have := add_le_add hBe hNW
      calc A / N * (B ^ e + N * W) ≤ A / N * (N * V ^ 18 + N * V ^ 18) :=
            mul_le_mul_of_nonneg_left this hAN
        _ = 2 * A * V ^ 18 := by field_simp; ring
    calc A / N * Dw = C2 * (B ^ 3 * (N * W)) ^ η * (A / N * (B ^ e + N * W)) := by
          rw [hDw]; ring
      _ ≤ C2 * V ^ 8 * (2 * A * V ^ 18) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpowη hC2) h1 (by positivity) (by positivity)
      _ = 2 * C2 * V ^ 26 * A := by ring
  have hV27 : V ^ 27 ≤ X ^ ε := by
    rw [hV, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by push_cast; linarith)
  have hV26 : V * V ^ 26 = V ^ 27 := by ring
  calc C16 * X ^ η * (A + A / N * Dw) ≤ C16 * V * (A + 2 * C2 * V ^ 26 * A) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ C16 * V * (V ^ 26 * A + 2 * C2 * V ^ 26 * A) := by
        gcongr
        exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hV1)
    _ = C16 * (1 + 2 * C2) * V ^ 27 * A := by ring
    _ ≤ C16 * (1 + 2 * C2) * X ^ ε * A := by gcongr

/-- `(x^a)^n = x^{n a}`. -/
theorem rpow_pow_eq {x : ℝ} (hx : 0 ≤ x) (a : ℝ) (n : ℕ) : (x ^ a) ^ n = x ^ ((n : ℝ) * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm]

/-- The other case of Proposition 2.6, given the main case `hI` (`h1_caseI`). -/
theorem h1_of_caseI {e : ℝ} (he1 : 1 ≤ e) (he2 : e ≤ 2)
    (hI : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T →
      1 ≤ N → N ^ 2 ≤ Q ^ 2 * k * T * N ^ (1 / e) →
        YoungBound Θ Q k T N (C * (Q * k * T * N) ^ ε * (Q ^ 2 * k * T))) :
    H1 Θ (2 - 1 / e) := by
  intro ε hε
  set ε1 := ε / 8 with hε1
  obtain ⟨CI, hCI0, hCI⟩ := hI ε1 (by positivity)
  set η := min (ε / 32) (1 / 4) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη32 : 32 * η ≤ ε := by have := min_le_left (ε / 32) (1 / 4); linarith
  have hη4 : 4 * η ≤ 1 := by have := min_le_right (ε / 32) (1 / 4); linarith
  obtain ⟨K, C₀, hK, hC₀, hpush⟩ := youngBound_push_Q hη
  refine ⟨CI + C₀ * CI * K ^ ε1 * K ^ 2, by positivity, fun Q T N k hQ hk hT hN ↦ ?_⟩
  obtain ⟨hX1, hQX, hkX, hTX, hNX⟩ := le_prod_facts hQ hk hT hN
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he0 : 0 < e := by linarith
  set A := Q ^ 2 * k * T with hAdef
  set X := Q * k * T * N with hXdef
  have hA : 1 ≤ A := by
    have := one_le_pow₀ (n := 2) hQ
    have := one_le_mul_of_one_le_of_one_le this hk'
    exact one_le_mul_of_one_le_of_one_le this hT
  have hNe1 : 1 ≤ N ^ (1 / e) := Real.one_le_rpow hN (by positivity)
  have hNe' : 0 ≤ N ^ (2 - 1 / e) := by positivity
  have hXε1 : X ^ ε1 ≤ X ^ ε := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  by_cases hc : N ^ 2 ≤ A * N ^ (1 / e)
  · refine youngBound_mono (hCI Q T N k hQ hk hT hN hc) ?_
    have : CI ≤ CI + C₀ * CI * K ^ ε1 * K ^ 2 := le_add_of_nonneg_right (by positivity)
    show CI * X ^ ε1 * A ≤ (CI + C₀ * CI * K ^ ε1 * K ^ 2) * X ^ ε * (A + N ^ (2 - 1 / e))
    gcongr
    linarith
  push Not at hc
  have hAN : 0 < A * N ^ (1 / e) := by positivity
  set Y := √(N ^ 2 / (A * N ^ (1 / e))) with hYdef
  have hY2 : Y ^ 2 = N ^ 2 / (A * N ^ (1 / e)) := Real.sq_sqrt (by positivity)
  have hY1 : 1 ≤ Y := Real.one_le_sqrt.2 (by rw [le_div_iff₀ hAN]; linarith)
  have hYN : Y ≤ N := by
    rw [hYdef, Real.sqrt_le_left (by linarith)]
    exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hA hNe1)
  have hYX : Y ≤ X ^ 4 := hYN.trans (hNX.trans (le_self_pow₀ hX1 (by norm_num)))
  set V4 := (X ^ 4) ^ η with hV4
  have hV40 : 0 ≤ V4 := by positivity
  have hV4X : V4 ≤ X := pow_rpow_le_self hX1 hη.le (by push_cast; linarith)
  set D := CI * (X * Y * (K * V4)) ^ ε1 * ((Q * Y * (K * V4)) ^ 2 * k * T) with hD
  have hD0 : 0 ≤ D := by positivity
  have hfin := hpush Q T N k hQ hk hT hN Y hY1 hYX D hD0 fun Q' h1 h2 ↦ by
    have hQ' : 1 ≤ Q' := le_trans hQ (le_trans (le_mul_of_one_le_right (by linarith) hY1) h1)
    have hc' : N ^ 2 ≤ Q' ^ 2 * k * T * N ^ (1 / e) := by
      have hQQ : (Q * Y) ^ 2 ≤ Q' ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have e1 : (Q * Y) ^ 2 * k * T * N ^ (1 / e) = N ^ 2 := by
        rw [mul_pow, hY2, hAdef]; field_simp
      calc N ^ 2 = (Q * Y) ^ 2 * k * T * N ^ (1 / e) := e1.symm
        _ ≤ Q' ^ 2 * k * T * N ^ (1 / e) := by gcongr
    refine youngBound_mono (hCI Q' T N k hQ' hk hT hN hc') ?_
    have hX' : Q' * k * T * N ≤ X * Y * (K * V4) := by
      calc Q' * k * T * N ≤ Q * Y * (K * V4) * k * T * N := by gcongr
        _ = X * Y * (K * V4) := by rw [hXdef]; ring
    rw [hD]
    gcongr
    all_goals first
      | exact Real.rpow_le_rpow (by positivity) hX' (by positivity)
      | exact le_trans (by positivity) h1
  refine youngBound_mono hfin ?_
  -- the arithmetic
  have hAY : A * Y ^ 2 = N ^ (2 - 1 / e) := by
    rw [hY2, rpow_two_sub (by linarith)]; field_simp
  have hbase : X * Y * (K * V4) ≤ K * X ^ 3 := by
    calc X * Y * (K * V4) ≤ X * X * (K * X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hYN.trans hNX) (by linarith))
            (mul_le_mul_of_nonneg_left hV4X hK.le) (by positivity) (by positivity)
      _ = K * X ^ 3 := by ring
  have hpow1 : (X * Y * (K * V4)) ^ ε1 ≤ K ^ ε1 * X ^ (3 * ε1) := by
    calc (X * Y * (K * V4)) ^ ε1 ≤ (K * X ^ 3) ^ ε1 := Real.rpow_le_rpow (by positivity) hbase
          (by positivity)
      _ = K ^ ε1 * X ^ (3 * ε1) := by
          rw [Real.mul_rpow hK.le (by positivity), pow_rpow_comm' (by linarith), rpow_pow_eq
            (by linarith)]
          push_cast; ring_nf
  have hV42 : V4 ^ 2 = X ^ (8 * η) := by
    rw [hV4, pow_rpow_comm' (by linarith), rpow_pow_eq (by linarith), rpow_pow_eq (by linarith)]
    push_cast; ring_nf
  have hXexp : X ^ (3 * ε1) * X ^ (8 * η) ≤ X ^ ε := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by rw [hε1]; linarith)
  have hDle : D ≤ CI * K ^ ε1 * K ^ 2 * X ^ ε * N ^ (2 - 1 / e) := by
    have e1 : (Q * Y * (K * V4)) ^ 2 * k * T = K ^ 2 * V4 ^ 2 * (A * Y ^ 2) := by
      rw [hAdef]; ring
    rw [hD, e1, hAY, hV42]
    calc CI * (X * Y * (K * V4)) ^ ε1 * (K ^ 2 * X ^ (8 * η) * N ^ (2 - 1 / e))
        ≤ CI * (K ^ ε1 * X ^ (3 * ε1)) * (K ^ 2 * X ^ (8 * η) * N ^ (2 - 1 / e)) := by
          gcongr
      _ = CI * K ^ ε1 * K ^ 2 * (X ^ (3 * ε1) * X ^ (8 * η)) * N ^ (2 - 1 / e) := by ring
      _ ≤ CI * K ^ ε1 * K ^ 2 * X ^ ε * N ^ (2 - 1 / e) := by gcongr
  calc C₀ * D ≤ C₀ * (CI * K ^ ε1 * K ^ 2 * X ^ ε * N ^ (2 - 1 / e)) :=
        mul_le_mul_of_nonneg_left hDle hC₀.le
    _ = (C₀ * CI * K ^ ε1 * K ^ 2) * X ^ ε * N ^ (2 - 1 / e) := by ring
    _ ≤ (CI + C₀ * CI * K ^ ε1 * K ^ 2) * X ^ ε * (A + N ^ (2 - 1 / e)) := by
        gcongr
        · exact le_add_of_nonneg_left hCI0
        · linarith

/-! ### Proposition 2.5 -/

theorem A_le_X_sq {Q T N : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T) (hN : 1 ≤ N) :
    Q ^ 2 * k * T ≤ (Q * k * T * N) ^ 2 := by
  obtain ⟨hX1, hQX, hkX, hTX, hNX⟩ := le_prod_facts hQ hk hT hN
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : Q * k * T ≤ Q * k * T * N := le_mul_of_one_le_right (by positivity) hN
  calc Q ^ 2 * k * T = Q * (Q * k * T) := by ring
    _ ≤ (Q * k * T * N) * (Q * k * T * N) := mul_le_mul hQX h1 (by positivity) (by linarith)
    _ = (Q * k * T * N) ^ 2 := by ring

/-- The main case of Proposition 2.5: `(Q²kT)² ≤ N (Q²kT)^{1/e}`, i.e. `(Q²kT)^{2-1/e} ≤ N`. -/
theorem h2_caseI (T15 : Theorem15' Θ) {e : ℝ} (he1 : 1 ≤ e) (he2 : e ≤ 2) (h : H1 allΘ e) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N →
      (Q ^ 2 * k * T) ^ 2 ≤ N * (Q ^ 2 * k * T) ^ (1 / e) →
        YoungBound Θ Q k T N (C * (Q * k * T * N) ^ ε * N) := by
  intro ε hε
  set η := min (ε / 30) (1 / 60) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη30 : 30 * η ≤ ε := by have := min_le_left (ε / 30) (1 / 60); linarith
  have hη60 : 60 * η ≤ 1 := by have := min_le_right (ε / 30) (1 / 60); linarith
  obtain ⟨C15, hC15, hT15⟩ := T15 η hη
  obtain ⟨C1, hC1, hDP⟩ := deltaPrime_of_h1 he1 h hη
  refine ⟨C15 * (1 + 2 * C1), by positivity, fun Q T N k hQ hk hT hN hcase ↦ ?_⟩
  obtain ⟨hX1, hQX, hkX, hTX, hNX⟩ := le_prod_facts hQ hk hT hN
  have hAX := A_le_X_sq hQ hk hT hN
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set A := Q ^ 2 * k * T with hAdef
  set X := Q * k * T * N with hXdef
  have hA : 1 ≤ A := by
    have := one_le_pow₀ (n := 2) hQ
    have := one_le_mul_of_one_le_of_one_le this hk'
    exact one_le_mul_of_one_le_of_one_le this hT
  have he0 : 0 < e := by linarith
  have hAe : A ^ (1 / e) ≤ A := by
    calc A ^ (1 / e) ≤ A ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA (by rw [div_le_one he0]; exact he1)
      _ = A := Real.rpow_one A
  have hAN : A ≤ N := by nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ A by linarith) (1 / e)]
  have hcond : A ≤ N := hAN
  set Ns := Q ^ 4 * k ^ 2 * T ^ 2 / N with hNs
  have hNsA : Ns = A ^ 2 / N := by rw [hNs, hAdef]; ring
  have hNs0 : 0 ≤ Ns := by positivity
  set W := (Q ^ 2 * k * T * Ns) ^ η with hW
  have hW0 : 0 ≤ W := by positivity
  set V := X ^ η with hV
  have hV1 : 1 ≤ V := Real.one_le_rpow hX1 hη.le
  have hWV : W ≤ V ^ 6 := by
    rw [hW, hV, ← pow_rpow_comm' (by linarith)]
    refine Real.rpow_le_rpow (by positivity) ?_ hη.le
    rw [hNsA]
    have h1 : A * (A ^ 2 / N) ≤ A ^ 3 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith [pow_pos (by linarith : (0:ℝ) < A) 3]
    calc A * (A ^ 2 / N) ≤ A ^ 3 := h1
      _ ≤ ((X) ^ 2) ^ 3 := pow_le_pow_left₀ (by linarith) hAX 3
      _ = X ^ 6 := by ring
  set B := A * W ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  set Dw := C1 * (B ^ 3 * (Ns * W)) ^ η * (B + (Ns * W) ^ e) with hDw
  have hbar : DeltaPrimeBarBound η Q k T Ns Dw := by
    intro R U M hR1 hR2 hU1 hU2 hM1 hM2
    refine deltaPrimeBound_mono (hDP R U M k (by linarith)) ?_
    have hRk : R ^ 2 * k * U ≤ B := by
      have hR : R ^ 2 ≤ (Q * W) ^ 2 := pow_le_pow_left₀ (by linarith) hR2 2
      calc R ^ 2 * k * U ≤ (Q * W) ^ 2 * k * (T * W) := by gcongr; linarith
        _ = B := by rw [hB, hAdef]; ring
    have hRk0 : 0 ≤ R ^ 2 * k * U := by
      have : 0 ≤ U := by linarith
      positivity
    have hM0 : 0 ≤ M := by linarith
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (mul_le_mul (pow_le_pow_left₀ hRk0 hRk 3) hM2 hM0 (by positivity)) hη.le) hC1)
      (add_le_add hRk (Real.rpow_le_rpow hM0 hM2 (by linarith))) (by positivity)
      (by positivity)
  have hY := hT15 Q T N k hQ hk hT hN hcond Dw (by positivity) hbar
  refine youngBound_mono hY ?_
  -- the arithmetic
  have hA2N : A ^ 2 / N ≤ A ^ (1 / e) := by
    rw [div_le_iff₀ (by linarith)]; linarith [mul_comm N (A ^ (1 / e))]
  have hNsWe : (Ns * W) ^ e ≤ A * V ^ 18 := by
    rw [Real.mul_rpow hNs0 hW0, hNsA]
    have h1 : (A ^ 2 / N) ^ e ≤ A := by
      calc (A ^ 2 / N) ^ e ≤ (A ^ (1 / e)) ^ e :=
            Real.rpow_le_rpow (by positivity) hA2N (by linarith)
        _ = A := rpow_inv_rpow' (by linarith) he0
    have h2 : W ^ e ≤ (V ^ 6) ^ 2 := rpow_le_sq_of_le hW0 hWV (one_le_pow₀ hV1) (by linarith) he2
    have h3 : (V ^ 6) ^ 2 ≤ V ^ 18 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hV1 (by norm_num)
    exact mul_le_mul h1 (h2.trans h3) (by positivity) (by linarith)
  have hBle : B ≤ A * V ^ 18 := by
    rw [hB]
    calc A * W ^ 3 ≤ A * (V ^ 6) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW0 hWV 3) (by linarith)
      _ = A * V ^ 18 := by ring
  have hpowη : (B ^ 3 * (Ns * W)) ^ η ≤ V ^ 11 := by
    have hNsle : Ns ≤ X ^ 4 := by
      rw [hNsA]
      calc A ^ 2 / N ≤ A ^ 2 := div_le_self (by positivity) hN
        _ ≤ (X ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hAX 2
        _ = X ^ 4 := by ring
    have h1 : B ^ 3 * (Ns * W) ≤ X ^ 10 * V ^ 60 := by
      have hB' : B ≤ X ^ 2 * V ^ 18 := by
        rw [hB]
        calc A * W ^ 3 ≤ X ^ 2 * (V ^ 6) ^ 3 :=
              mul_le_mul hAX (pow_le_pow_left₀ hW0 hWV 3) (by positivity) (by positivity)
          _ = X ^ 2 * V ^ 18 := by ring
      calc B ^ 3 * (Ns * W) ≤ (X ^ 2 * V ^ 18) ^ 3 * (X ^ 4 * V ^ 6) :=
            mul_le_mul (pow_le_pow_left₀ hB0 hB' 3) (mul_le_mul hNsle hWV hW0 (by positivity))
              (by positivity) (by positivity)
        _ = X ^ 10 * V ^ 60 := by ring
    calc (B ^ 3 * (Ns * W)) ^ η ≤ (X ^ 10 * V ^ 60) ^ η :=
          Real.rpow_le_rpow (by positivity) h1 hη.le
      _ = (X ^ 10) ^ η * (V ^ 60) ^ η := Real.mul_rpow (by positivity) (by positivity)
      _ = V ^ 10 * (V ^ 60) ^ η := by rw [pow_rpow_comm' (by linarith)]
      _ ≤ V ^ 10 * V := mul_le_mul_of_nonneg_left
          (pow_rpow_le_self hV1 hη.le (by push_cast; linarith)) (by positivity)
      _ = V ^ 11 := by ring
  have hDw : N / A * Dw ≤ 2 * C1 * V ^ 29 * N := by
    have hNA0 : 0 ≤ N / A := by positivity
    have h1 : N / A * (B + (Ns * W) ^ e) ≤ 2 * N * V ^ 18 := by
      have := add_le_add hBle hNsWe
      calc N / A * (B + (Ns * W) ^ e) ≤ N / A * (A * V ^ 18 + A * V ^ 18) :=
            mul_le_mul_of_nonneg_left this hNA0
        _ = 2 * N * V ^ 18 := by field_simp; ring
    calc N / A * Dw = C1 * (B ^ 3 * (Ns * W)) ^ η * (N / A * (B + (Ns * W) ^ e)) := by
          rw [hDw]; ring
      _ ≤ C1 * V ^ 11 * (2 * N * V ^ 18) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpowη hC1) h1 (by positivity) (by positivity)
      _ = 2 * C1 * V ^ 29 * N := by ring
  have hV30 : V ^ 30 ≤ X ^ ε := by
    rw [hV, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by push_cast; linarith)
  calc C15 * X ^ η * (N + N / A * Dw) ≤ C15 * V * (N + 2 * C1 * V ^ 29 * N) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ C15 * V * (V ^ 29 * N + 2 * C1 * V ^ 29 * N) := by
        gcongr
        exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hV1)
    _ = C15 * (1 + 2 * C1) * V ^ 30 * N := by ring
    _ ≤ C15 * (1 + 2 * C1) * X ^ ε * N := by gcongr

/-- **Young's Proposition 2.5**: Theorem 1.5 and `H1(e)` give `H2(2 - 1/e)`. -/
theorem h2_of_h1 (T15 : Theorem15' Θ) {e : ℝ} (he1 : 1 ≤ e) (he2 : e ≤ 2) (h : H1 allΘ e) :
    H2 Θ (2 - 1 / e) := by
  intro ε hε
  set ε1 := ε / 12 with hε1
  obtain ⟨CI, hCI0, hCI⟩ := h2_caseI T15 he1 he2 h ε1 (by positivity)
  set η := min (ε / 8) (1 / 4) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη8 : 8 * η ≤ ε := by have := min_le_left (ε / 8) (1 / 4); linarith
  have hη4 : 4 * η ≤ 1 := by have := min_le_right (ε / 8) (1 / 4); linarith
  obtain ⟨K, C₀, hK, hC₀, hpush⟩ := youngBound_push_N hη
  refine ⟨CI + C₀ * CI * K ^ ε1 * K, by positivity, fun Q T N k hQ hk hT hN ↦ ?_⟩
  obtain ⟨hX1, hQX, hkX, hTX, hNX⟩ := le_prod_facts hQ hk hT hN
  have hAX := A_le_X_sq hQ hk hT hN
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he0 : 0 < e := by linarith
  set A := Q ^ 2 * k * T with hAdef
  set X := Q * k * T * N with hXdef
  have hA : 1 ≤ A := by
    have := one_le_pow₀ (n := 2) hQ
    have := one_le_mul_of_one_le_of_one_le this hk'
    exact one_le_mul_of_one_le_of_one_le this hT
  have hAe1 : 1 ≤ A ^ (1 / e) := Real.one_le_rpow hA (by positivity)
  have hAe' : 0 ≤ A ^ (2 - 1 / e) := by positivity
  have hXε1 : X ^ ε1 ≤ X ^ ε := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  by_cases hc : A ^ 2 ≤ N * A ^ (1 / e)
  · refine youngBound_mono (hCI Q T N k hQ hk hT hN hc) ?_
    show CI * X ^ ε1 * N ≤ (CI + C₀ * CI * K ^ ε1 * K) * X ^ ε * (A ^ (2 - 1 / e) + N)
    gcongr
    all_goals first
      | exact le_add_of_nonneg_right (by positivity)
      | linarith
  push Not at hc
  have hNA : 0 < N * A ^ (1 / e) := by positivity
  set Y := A ^ 2 / (N * A ^ (1 / e)) with hYdef
  have hY1 : 1 ≤ Y := by rw [hYdef, le_div_iff₀ hNA]; linarith
  have hYX : Y ≤ X ^ 4 := by
    calc Y ≤ A ^ 2 := div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hN hAe1)
      _ ≤ (X ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hAX 2
      _ = X ^ 4 := by ring
  set V4 := (X ^ 4) ^ η with hV4
  have hV40 : 0 ≤ V4 := by positivity
  have hV4X : V4 ≤ X := pow_rpow_le_self hX1 hη.le (by push_cast; linarith)
  set D := CI * (X * Y * (K * V4)) ^ ε1 * (N * Y * (K * V4)) with hD
  have hD0 : 0 ≤ D := by positivity
  have hfin := hpush Q T N k hQ hk hT hN Y hY1 hYX D hD0 fun N' h1 h2 ↦ by
    have hN' : 1 ≤ N' := le_trans hN (le_trans (le_mul_of_one_le_right (by linarith) hY1) h1)
    have hc' : A ^ 2 ≤ N' * A ^ (1 / e) := by
      have e1 : N * Y * A ^ (1 / e) = A ^ 2 := by rw [hYdef]; field_simp
      calc A ^ 2 = N * Y * A ^ (1 / e) := e1.symm
        _ ≤ N' * A ^ (1 / e) := by gcongr
    refine youngBound_mono (hCI Q T N' k hQ hk hT hN' hc') ?_
    have hX' : Q * k * T * N' ≤ X * Y * (K * V4) := by
      calc Q * k * T * N' ≤ Q * k * T * (N * Y * (K * V4)) := by gcongr
        _ = X * Y * (K * V4) := by rw [hXdef]; ring
    rw [hD]
    gcongr
    all_goals first
      | exact Real.rpow_le_rpow (by positivity) hX' (by positivity)
      | exact h2
  refine youngBound_mono hfin ?_
  -- the arithmetic
  have hNY : N * Y = A ^ (2 - 1 / e) := by
    rw [hYdef, rpow_two_sub (by linarith)]; field_simp
  have hYle : Y ≤ X ^ 4 := hYX
  have hbase : X * Y * (K * V4) ≤ K * X ^ 6 := by
    calc X * Y * (K * V4) ≤ X * X ^ 4 * (K * X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hYle (by linarith))
            (mul_le_mul_of_nonneg_left hV4X hK.le) (by positivity) (by positivity)
      _ = K * X ^ 6 := by ring
  have hpow1 : (X * Y * (K * V4)) ^ ε1 ≤ K ^ ε1 * X ^ (6 * ε1) := by
    calc (X * Y * (K * V4)) ^ ε1 ≤ (K * X ^ 6) ^ ε1 := Real.rpow_le_rpow (by positivity) hbase
          (by positivity)
      _ = K ^ ε1 * X ^ (6 * ε1) := by
          rw [Real.mul_rpow hK.le (by positivity), pow_rpow_comm' (by linarith), rpow_pow_eq
            (by linarith)]
          push_cast; ring_nf
  have hV4' : V4 = X ^ (4 * η) := by
    rw [hV4, pow_rpow_comm' (by linarith), rpow_pow_eq (by linarith)]
    push_cast; ring_nf
  have hXexp : X ^ (6 * ε1) * X ^ (4 * η) ≤ X ^ ε := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by rw [hε1]; linarith)
  have hDle : D ≤ CI * K ^ ε1 * K * X ^ ε * A ^ (2 - 1 / e) := by
    have e1 : N * Y * (K * V4) = K * V4 * (N * Y) := by ring
    rw [hD, e1, hNY, hV4']
    calc CI * (X * Y * (K * X ^ (4 * η))) ^ ε1 * (K * X ^ (4 * η) * A ^ (2 - 1 / e))
        ≤ CI * (K ^ ε1 * X ^ (6 * ε1)) * (K * X ^ (4 * η) * A ^ (2 - 1 / e)) := by
          gcongr
          rw [← hV4']; exact hpow1
      _ = CI * K ^ ε1 * K * (X ^ (6 * ε1) * X ^ (4 * η)) * A ^ (2 - 1 / e) := by ring
      _ ≤ CI * K ^ ε1 * K * X ^ ε * A ^ (2 - 1 / e) := by gcongr
  calc C₀ * D ≤ C₀ * (CI * K ^ ε1 * K * X ^ ε * A ^ (2 - 1 / e)) :=
        mul_le_mul_of_nonneg_left hDle hC₀.le
    _ = (C₀ * CI * K ^ ε1 * K) * X ^ ε * A ^ (2 - 1 / e) := by ring
    _ ≤ (CI + C₀ * CI * K ^ ε1 * K) * X ^ ε * (A ^ (2 - 1 / e) + N) := by
        gcongr
        · exact le_add_of_nonneg_left hCI0
        · linarith

/-- **Young's Proposition 2.6**: Theorem 1.6 and `H2(e)` give `H1(2 - 1/e)`. -/
theorem h1_of_h2 (T16 : Theorem16' Θ) {e : ℝ} (he1 : 1 ≤ e) (he2 : e ≤ 2) (h : H2 allΘ e) :
    H1 Θ (2 - 1 / e) :=
  h1_of_caseI he1 he2 (h1_caseI T16 he1 he2 h)

/-- **The bootstrap for a sub-family `Θ`.** If Theorems 1.5 and 1.6 hold for `Δ_Θ` (with the
full `\bar{Δ'}` on the right, as in Young's Section 5) and every bound `H1`, `H2` for `Δ_Θ`
transfers to `Δ`, then Theorem 1.1 holds. For `Θ = primΘ` the transfer is
`Δ ≤ ∑_{j ∣ k} Δ_prim(Q, j, T, N)` together with the divisor bound. -/
theorem theorem11_of_theta (T15 : Theorem15' Θ) (T16 : Theorem16' Θ)
    (tr1 : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → H1 Θ e → H1 allΘ e)
    (tr2 : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → H2 Θ e → H2 allΘ e) : Theorem11 := by
  have hr : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → 1 ≤ 2 - 1 / e ∧ 2 - 1 / e ≤ 2 := fun e he1 _ ↦ by
    have h0 : 0 < 1 / e := by positivity
    have h1 : 1 / e ≤ 1 := by rw [div_le_one (by linarith)]; exact he1
    constructor <;> linarith
  exact theorem11_of_props
    (fun e he1 he2 h ↦ tr2 _ (hr e he1 he2).1 (hr e he1 he2).2 (h2_of_h1 T15 he1 he2 h))
    (fun e he1 he2 h ↦ tr1 _ (hr e he1 he2).1 (hr e he1 he2).2 (h1_of_h2 T16 he1 he2 h))

/-- **Young's Theorem 1.1 from Theorems 1.5 and 1.6 in the ranges `Q²kT ≤ N` and `N ≤ Q²kT`.** -/
theorem theorem11_of_theorem15'_theorem16' (T15 : Theorem15' allΘ) (T16 : Theorem16' allΘ) :
    Theorem11 :=
  theorem11_of_props (fun _ he1 he2 h ↦ h2_of_h1 T15 he1 he2 h)
    (fun _ he1 he2 h ↦ h1_of_h2 T16 he1 he2 h)

/-- **Young's Theorem 1.1 from Theorems 1.5 and 1.6** (the bootstrap of Section 2). -/
theorem theorem11_of_theorem15_theorem16 (T15 : Theorem15) (T16 : Theorem16) : Theorem11 :=
  theorem11_of_theorem15'_theorem16' (theorem15'_of_theorem15 T15) (theorem16'_of_theorem16 T16)

end Young.Hybrid
