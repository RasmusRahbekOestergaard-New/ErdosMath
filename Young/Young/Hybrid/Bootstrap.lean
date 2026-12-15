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
def HBound (Θ : ThetaSel) (F : ℝ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N →
    YoungBound Θ Q k T N (C * (Q * k * T * N) ^ ε * F Q k T N)

/-- Young's hypothesis `H1(e)`: `Δ ≪ X^ε (Q²kT + N^e)`. -/
def H1 (Θ : ThetaSel) (e : ℝ) : Prop := HBound Θ fun Q k T N ↦ Q ^ 2 * k * T + N ^ e

/-- Young's hypothesis `H2(e)`: `Δ ≪ X^ε ((Q²kT)^e + N)`. -/
def H2 (Θ : ThetaSel) (e : ℝ) : Prop := HBound Θ fun Q k T N ↦ (Q ^ 2 * k * T) ^ e + N

theorem pairs_eq_empty {N : ℝ} (hN : N < 1) : pairs N = ∅ := by
  unfold pairs
  rw [Nat.floor_eq_zero.2 hN]
  simp

theorem youngBound_of_lt_one {Θ : ThetaSel} {Q T N D : ℝ} {k : ℕ} (hN : N < 1) :
    YoungBound Θ Q k T N D := by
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
theorem deltaPrime_of_h2 {e : ℝ} (he : 1 ≤ e) (h : H2 allΘ e) {η : ℝ} (hη : 0 < η) :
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
theorem deltaPrime_of_h1 {e : ℝ} (he : 1 ≤ e) (h : H1 allΘ e) {η : ℝ} (hη : 0 < η) :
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

/-! ### The two ends of the chain -/

theorem one_add_log_le {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    1 + log x ≤ (1 + 1 / ε) * x ^ ε := by
  have h1 : log x ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hε
  have h2 : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have e : (1 + 1 / ε) * x ^ ε = x ^ ε + x ^ ε / ε := by ring
  linarith

/-- **The trivial bound gives `H2(2)`.** -/
theorem h2_two {Θ : ThetaSel} : H2 Θ 2 := by
  intro ε hε
  refine ⟨12400 * (1 + 1 / ε) ^ 2, by positivity, fun Q T N k hQ hk hT hN ↦ ?_⟩
  obtain ⟨hX1, hQX, hkX, hTX, hNX⟩ := le_prod_facts hQ hk hT hN
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine youngBound_mono (trivial_bound hQ hk hT hN) ?_
  set A := Q ^ 2 * k * T
  set X := Q * k * T * N
  have hA : 1 ≤ A := by
    have := one_le_pow₀ (n := 2) hQ
    have := one_le_mul_of_one_le_of_one_le this hk'
    exact one_le_mul_of_one_le_of_one_le this hT
  have hN1 := one_add_log_le hN hε
  have hT1 := one_add_log_le hT hε
  have hNT : N ^ ε * T ^ ε ≤ X ^ ε := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    refine Real.rpow_le_rpow (by positivity) ?_ hε.le
    have : N * T ≤ X := by
      have h1 : 1 ≤ Q * k := one_le_mul_of_one_le_of_one_le hQ hk'
      calc N * T = 1 * T * N := by ring
        _ ≤ Q * k * T * N := by gcongr
    exact this
  have hsq : A * √N ≤ (A ^ 2 + N) / 2 := by
    have h := sq_nonneg (A - √N)
    have := Real.sq_sqrt (show (0 : ℝ) ≤ N by linarith)
    nlinarith
  show _ ≤ _ * _ * ((Q ^ 2 * k * T) ^ (2 : ℝ) + N)
  rw [Real.rpow_two]
  have hlogs : (1 + log N) * (1 + log T) ≤ (1 + 1 / ε) ^ 2 * X ^ ε := by
    calc (1 + log N) * (1 + log T) ≤ ((1 + 1 / ε) * N ^ ε) * ((1 + 1 / ε) * T ^ ε) :=
          mul_le_mul hN1 hT1 (by linarith [Real.log_nonneg hT]) (by positivity)
      _ = (1 + 1 / ε) ^ 2 * (N ^ ε * T ^ ε) := by ring
      _ ≤ (1 + 1 / ε) ^ 2 * X ^ ε := mul_le_mul_of_nonneg_left hNT (by positivity)
  have hpos : 0 ≤ A * √N + N := by positivity
  calc 6200 * (1 + log N) * (1 + log T) * (A * √N + N)
      = 6200 * ((1 + log N) * (1 + log T)) * (A * √N + N) := by ring
    _ ≤ 6200 * ((1 + 1 / ε) ^ 2 * X ^ ε) * (A * √N + N) := by gcongr
    _ ≤ 6200 * ((1 + 1 / ε) ^ 2 * X ^ ε) * (2 * (A ^ 2 + N)) := by
        gcongr; nlinarith
    _ = 12400 * (1 + 1 / ε) ^ 2 * X ^ ε * (A ^ 2 + N) := by ring

/-- **`H1(e)` for `e` arbitrarily close to `1` gives Theorem 1.1.** -/
theorem theorem11_of_h1 (h : ∀ δ : ℝ, 0 < δ → ∃ e, 1 ≤ e ∧ e ≤ 1 + δ ∧ H1 allΘ e) : Theorem11 := by
  intro ε hε
  obtain ⟨e, he1, he2, he⟩ := h (ε / 2) (by positivity)
  obtain ⟨C, hC0, hC⟩ := he (ε / 2) (by positivity)
  refine ⟨C, fun Q T N k hQ hk hT hN ↦ youngBound_mono (hC Q T N k hQ hk hT hN) ?_⟩
  obtain ⟨hX1, -, -, -, hNX⟩ := le_prod_facts hQ hk hT hN
  set X := Q * k * T * N
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hA : 0 ≤ Q ^ 2 * k * T := by positivity
  have hXh : 1 ≤ X ^ (ε / 2) := Real.one_le_rpow hX1 (by positivity)
  have hNe : N ^ e ≤ N * X ^ (ε / 2) := by
    calc N ^ e ≤ N ^ (1 + ε / 2) := Real.rpow_le_rpow_of_exponent_le hN he2
      _ = N * N ^ (ε / 2) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
      _ ≤ N * X ^ (ε / 2) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith) hNX (by positivity)) (by linarith)
  have hXX : X ^ ε = X ^ (ε / 2) * X ^ (ε / 2) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  have key : Q ^ 2 * k * T + N ^ e ≤ X ^ (ε / 2) * (Q ^ 2 * k * T + N) := by
    have : Q ^ 2 * k * T ≤ X ^ (ε / 2) * (Q ^ 2 * k * T) := le_mul_of_one_le_left hA hXh
    nlinarith
  calc C * X ^ (ε / 2) * (Q ^ 2 * k * T + N ^ e)
      ≤ C * X ^ (ε / 2) * (X ^ (ε / 2) * (Q ^ 2 * k * T + N)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = C * X ^ ε * (Q ^ 2 * k * T + N) := by rw [hXX]; ring

/-- The exponents `e_n = 1 + 1/(n+1)`, with `2 - 1/e_n = e_{n+1}`. -/
theorem two_sub_inv_exp (n : ℕ) : 2 - 1 / (1 + 1 / ((n : ℝ) + 1)) = 1 + 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
  push_cast
  field_simp
  ring

/-- **The bootstrap**: Propositions 2.5 and 2.6, iterated from `H2(2)`, give Theorem 1.1. -/
theorem theorem11_of_props
    (P25 : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → H1 allΘ e → H2 allΘ (2 - 1 / e))
    (P26 : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → H2 allΘ e → H1 allΘ (2 - 1 / e)) : Theorem11 := by
  set ex : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1) with hex
  have hex1 : ∀ n, 1 ≤ ex n := fun n ↦ by
    simp only [hex]
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hex2 : ∀ n, ex n ≤ 2 := fun n ↦ by
    simp only [hex]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  have hstep : ∀ n, 2 - 1 / ex n = ex (n + 1) := fun n ↦ two_sub_inv_exp n
  have hH2 : ∀ n, H2 allΘ (ex (2 * n)) := by
    intro n
    induction n with
    | zero =>
      have : ex (2 * 0) = 2 := by simp only [hex]; norm_num
      rw [this]; exact h2_two
    | succ n ih =>
      have h1 := P26 _ (hex1 _) (hex2 _) ih
      rw [hstep] at h1
      have h2 := P25 _ (hex1 _) (hex2 _) h1
      rw [hstep] at h2
      simpa [show 2 * (n + 1) = 2 * n + 1 + 1 by ring] using h2
  refine theorem11_of_h1 fun δ hδ ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  refine ⟨ex (2 * n + 1), hex1 _, ?_, by rw [← hstep]; exact P26 _ (hex1 _) (hex2 _) (hH2 n)⟩
  simp only [hex]
  have hpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) + 1 := by positivity
  have : 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) ≤ δ := by
    rw [div_le_iff₀ hpos]
    rw [div_lt_iff₀ hδ] at hn
    push_cast
    nlinarith
  linarith

end Young.Hybrid
