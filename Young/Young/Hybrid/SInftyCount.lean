/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SInftyPieces

/-!
# Counting the pieces of `H_∞` (blueprint, Prop. 5.5 Step 9)

For box-supported coefficients, a piece that is not far has `M ≍ M'` (the box size) and
`V ≪ M Λ` (`near_facts`).
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid

theorem mem_Ioo_of_omega0_ne_zero {x : ℝ} (h : omega0 x ≠ 0) : x ∈ Set.Ioo (1 / 2 : ℝ) 2 := by
  by_contra h'; exact h (omega0_eq_zero h')

/-- Box support: `A_u ≠ 0` forces `u₁ ∈ [n₁, 2n₁)` and `u₂ ∈ [n₂, 2n₂)`. -/
def BoxSupp (A : ℕ × ℕ → ℂ) (n₁ n₂ : ℝ) : Prop :=
  ∀ u : ℕ × ℕ, A u ≠ 0 → n₁ ≤ u.1 ∧ (u.1 : ℝ) < 2 * n₁ ∧ n₂ ≤ u.2 ∧ (u.2 : ℝ) < 2 * n₂

theorem box_prod {A : ℕ × ℕ → ℂ} {n₁ n₂ : ℝ} (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hA : BoxSupp A n₁ n₂)
    {u v : ℕ × ℕ} (hu : A u ≠ 0) (hv : A v ≠ 0) :
    n₁ * n₂ ≤ ((u.1 * v.2 : ℕ) : ℝ) ∧ ((u.1 * v.2 : ℕ) : ℝ) < 4 * (n₁ * n₂) := by
  obtain ⟨a1, a2, -, -⟩ := hA u hu
  obtain ⟨-, -, b1, b2⟩ := hA v hv
  push_cast
  constructor
  · exact mul_le_mul a1 b1 hn₂ (hn₁.trans a1)
  · calc (u.1 : ℝ) * v.2 < (2 * n₁) * (2 * n₂) :=
          mul_lt_mul'' a2 b2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = 4 * (n₁ * n₂) := by ring

/-- **The near facts.** If a pair with box-supported coefficients contributes to the piece
`(i, j)` with `|log(m₁/m₂)| ≤ Λ`, then `M'/2 < M < 8M'`, `1/2 < V`, `V < 12M` and `V < 16MΛ`,
where `M = 2^i/2`, `V = 2^j/2`, `M' = n₁n₂`. -/
theorem near_facts {A : ℕ × ℕ → ℂ} {n₁ n₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hA : BoxSupp A n₁ n₂) {u v : ℕ × ℕ} (hu : A u ≠ 0) (hv : A v ≠ 0) {i j : ℕ} {Λ : ℝ}
    (hlt : v.1 * u.2 < u.1 * v.2)
    (hj : omega0 (2 * ((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / 2 ^ j) ≠ 0)
    (hi : omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) ≠ 0) (hΛ : |logRatio u v| ≤ Λ) :
    n₁ * n₂ / 2 < (2 : ℝ) ^ i / 2 ∧ (2 : ℝ) ^ i / 2 < 8 * (n₁ * n₂) ∧ 1 / 2 < (2 : ℝ) ^ j / 2 ∧
      (2 : ℝ) ^ j / 2 < 12 * ((2 : ℝ) ^ i / 2) ∧
      (2 : ℝ) ^ j / 2 < 16 * ((2 : ℝ) ^ i / 2) * Λ := by
  obtain ⟨m1lo, m1hi⟩ := box_prod hn₁.le hn₂.le hA hu hv
  obtain ⟨m2lo, m2hi⟩ := box_prod hn₁.le hn₂.le hA hv hu
  set m₁ : ℕ := u.1 * v.2 with hm₁
  set m₂ : ℕ := v.1 * u.2 with hm₂
  have hD : (((m₁ - m₂ : ℕ)) : ℝ) = (m₁ : ℝ) - m₂ := by rw [Nat.cast_sub hlt.le]
  have hD1 : (1 : ℝ) ≤ (m₁ : ℝ) - m₂ := by
    rw [← hD]; exact_mod_cast Nat.sub_pos_of_lt hlt
  obtain ⟨i1, i2⟩ := mem_Ioo_of_omega0_ne_zero hi
  obtain ⟨j1, j2⟩ := mem_Ioo_of_omega0_ne_zero hj
  rw [hD] at j1 j2
  have hpi : (0 : ℝ) < 2 ^ i := by positivity
  have hpj : (0 : ℝ) < 2 ^ j := by positivity
  rw [lt_div_iff₀ hpi] at i1
  rw [div_lt_iff₀ hpi] at i2
  rw [lt_div_iff₀ hpj] at j1
  rw [div_lt_iff₀ hpj] at j2
  have hM' : 0 < n₁ * n₂ := mul_pos hn₁ hn₂
  have hm2pos : (0 : ℝ) < m₂ := lt_of_lt_of_le hM' m2lo
  have hm1pos : (0 : ℝ) < m₁ := by linarith
  -- the log bound
  have hlog : ((m₁ : ℝ) - m₂) / m₁ ≤ Λ := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm1pos hm2pos)
    rw [Real.log_div hm1pos.ne' hm2pos.ne', inv_div] at h1
    have h2 : logRatio u v = Real.log m₁ - Real.log m₂ := rfl
    have h3 : ((m₁ : ℝ) - m₂) / m₁ = 1 - m₂ / m₁ := by field_simp
    rw [h3]
    linarith [le_abs_self (logRatio u v)]
  rw [div_le_iff₀ hm1pos] at hlog
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  -- `V/2 < D ≤ Λ m₁ < 4 Λ M' < 8 Λ M`
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans hΛ
  nlinarith


theorem pieceP_eq_zero_of_large (w : YWeight) (Q T ε : ℝ) {k g d r₀ : ℕ} {j : ℕ}
    (hr : 4 * 2 ^ j / (k * Q) < (r₀ : ℝ)) (A : ℕ × ℕ → ℂ) (N : ℝ) (B₀ i : ℕ) (t : ℝ) :
    pieceP w Q T ε k g d r₀ A N B₀ i j t = 0 := by
  unfold pieceP
  refine sum_eq_zero fun x hx ↦ sum_eq_zero fun u _ ↦ sum_eq_zero fun v _ ↦ ?_
  have hx1 : (1 : ℝ) ≤ x.1 := by exact_mod_cast (mem_allPrim.1 hx).1.1
  have : ¬ (((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q)) := by
    push_cast
    have : (r₀ : ℝ) ≤ r₀ * x.1 := le_mul_of_one_le_right (Nat.cast_nonneg _) hx1
    linarith
  have h' : ¬ ((∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧
      Nat.Coprime x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) ∧
      ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q)) := fun h ↦ this h.2.2
  rw [if_neg h']; ring

/-- The arithmetic of the `Δ'`-constraint for a near piece. -/
theorem near_constraint {g d k r₀ Mc b : ℕ} {Q T Λ M V M' : ℝ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hr₀ : 1 ≤ r₀) (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hΛ : 0 ≤ Λ) (hM0 : 0 < M) (hV0 : 0 < V)
    (hMc : 1 ≤ Mc) (hMcV : (Mc : ℝ) ≤ 8 * V / (k * Q * r₀)) (hb : b < Nat.clog 2 Mc + 1)
    (hV12 : V < 12 * M) (hVΛ : V < 16 * M * Λ) (hMM' : M < 8 * M') :
    ((g : ℝ) / d) * ((2 : ℝ) ^ b) ^ 2 * ((d * k * r₀ : ℕ) : ℝ) *
        (2 * (4 * T + 2 * Real.pi + 2 * Real.pi * (M / V))) ≤
      32768 * g * M' ^ 2 * (1024 * T * Λ ^ 2 + 1400 * Λ) / (k * Q ^ 2) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr' : (1 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hMc' : (1 : ℝ) ≤ Mc := by exact_mod_cast hMc
  have h2b : (2 : ℝ) ^ b ≤ 2 * Mc := by
    calc (2 : ℝ) ^ b ≤ 2 ^ (Nat.clog 2 Mc) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ 2 * Mc := two_pow_clog_le hMc
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  -- `k r₀ Mc² ≤ 64 V² / (k Q²)`
  have hMc2 : (k : ℝ) * r₀ * Mc ^ 2 ≤ 64 * V ^ 2 / (k * Q ^ 2) := by
    have h1 : (Mc : ℝ) * (k * Q * r₀) ≤ 8 * V := by
      rwa [le_div_iff₀ (by positivity)] at hMcV
    rw [le_div_iff₀ (by positivity)]
    have h2 : ((Mc : ℝ) * (k * Q * r₀)) ^ 2 ≤ (8 * V) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (k : ℝ) * r₀ * Mc ^ 2 * (k * Q ^ 2) * r₀ = ((Mc : ℝ) * (k * Q * r₀)) ^ 2 := by ring
    have h4 : (k : ℝ) * r₀ * Mc ^ 2 * (k * Q ^ 2) ≤ (k : ℝ) * r₀ * Mc ^ 2 * (k * Q ^ 2) * r₀ :=
      le_mul_of_one_le_right (by positivity) hr'
    nlinarith
  -- `V² sb ≤ M² (1024 T Λ² + 1400 Λ)`
  set sb := 4 * T + 2 * Real.pi + 2 * Real.pi * (M / V) with hsb
  have hVsb : V ^ 2 * sb ≤ M ^ 2 * (1024 * T * Λ ^ 2 + 1400 * Λ) := by
    have e : V ^ 2 * sb = 4 * T * V ^ 2 + 2 * Real.pi * V * V + 2 * Real.pi * M * V := by
      rw [hsb]; field_simp
    rw [e]
    have a1 : V ^ 2 ≤ (16 * M * Λ) ^ 2 := pow_le_pow_left₀ hV0.le hVΛ.le 2
    have a2 : V * V ≤ (12 * M) * (16 * M * Λ) := mul_le_mul hV12.le hVΛ.le hV0.le (by positivity)
    have a3 : M * V ≤ M * (16 * M * Λ) := mul_le_mul_of_nonneg_left hVΛ.le hM0.le
    have b1 : 4 * T * V ^ 2 ≤ 4 * T * (16 * M * Λ) ^ 2 := mul_le_mul_of_nonneg_left a1 (by positivity)
    have b2 : 2 * Real.pi * V * V ≤ 2 * Real.pi * ((12 * M) * (16 * M * Λ)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a2 (by positivity)
    have b3 : 2 * Real.pi * M * V ≤ 2 * Real.pi * (M * (16 * M * Λ)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a3 (by positivity)
    have c1 : 2 * Real.pi * ((12 * M) * (16 * M * Λ)) + 2 * Real.pi * (M * (16 * M * Λ)) ≤
        M ^ 2 * (1400 * Λ) := by
      have : 2 * Real.pi * ((12 * M) * (16 * M * Λ)) + 2 * Real.pi * (M * (16 * M * Λ)) =
          M ^ 2 * Λ * (416 * Real.pi) := by ring
      rw [this]
      have : M ^ 2 * Λ * (416 * Real.pi) ≤ M ^ 2 * Λ * 1400 :=
        mul_le_mul_of_nonneg_left (by nlinarith [Real.pi_lt_d2]) (by positivity)
      linarith
    nlinarith
  have hsb0 : 0 ≤ sb := by positivity
  have hM2 : M ^ 2 ≤ 64 * M' ^ 2 := by nlinarith
  calc ((g : ℝ) / d) * ((2 : ℝ) ^ b) ^ 2 * ((d * k * r₀ : ℕ) : ℝ) * (2 * sb)
      = 2 * g * ((2 : ℝ) ^ b) ^ 2 * (k * r₀) * sb := by
        push_cast; field_simp
    _ ≤ 2 * g * (2 * Mc) ^ 2 * (k * r₀) * sb := by gcongr
    _ = 8 * g * ((k : ℝ) * r₀ * Mc ^ 2) * sb := by ring
    _ ≤ 8 * g * (64 * V ^ 2 / (k * Q ^ 2)) * sb := by gcongr
    _ = 512 * g * (V ^ 2 * sb) / (k * Q ^ 2) := by ring
    _ ≤ 512 * g * (M ^ 2 * (1024 * T * Λ ^ 2 + 1400 * Λ)) / (k * Q ^ 2) := by gcongr
    _ ≤ 512 * g * (64 * M' ^ 2 * (1024 * T * Λ ^ 2 + 1400 * Λ)) / (k * Q ^ 2) := by gcongr
    _ = _ := by ring



open scoped Classical in
/-- **Each piece is near or far.** A uniform bound for one piece of `H_∞`, for box-supported
coefficients, given `Δ'`-type bounds `X Δ(R, ℓ, U, N) ≤ D₀` under the constraint `X R² ℓ U ≤ K_c`. -/
theorem exists_piece_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (w : YWeight) (n : ℕ) :
    ∃ Cn Cf Kp : ℝ, 0 ≤ Cn ∧ 0 ≤ Cf ∧ 0 < Kp ∧ ∀ (T Bw : ℝ), 1 ≤ T → (∀ x, w.w x ≤ Bw) →
    ∀ (Q : ℝ) (k g d r₀ : ℕ), 1 ≤ Q → 1 ≤ k → d ∣ g → 1 ≤ g → 1 ≤ r₀ →
    ∀ (A : ℕ × ℕ → ℂ) (N n₁ n₂ : ℝ) (B₀ i j : ℕ) (t : ℝ), 0 < N → 0 < n₁ → 0 < n₂ →
    BoxSupp A n₁ n₂ → N ≤ 8 * (n₁ * n₂) → r₀ ≤ B₀ → 4 * 2 ^ j / (k * Q) ≤ B₀ →
    ∀ Λ Kc D₀ : ℝ, 0 < Λ → 0 ≤ D₀ →
    32768 * g * (n₁ * n₂) ^ 2 * (1024 * T * Λ ^ 2 + 1400 * Λ) / (k * Q ^ 2) ≤ Kc →
    (∀ (X R U : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ ℓ → X ≤ g → X * R ^ 2 * ℓ * U ≤ Kc →
      YoungBound allΘ R ℓ U N (D₀ / X)) →
    ‖pieceP w Q T ε k g d r₀ A N B₀ i j t‖ ≤
      (Cn * ((Nat.clog 2 B₀ + 1 : ℕ) : ℝ) * (((g * k * B₀ : ℕ) : ℝ)) ^ ε * ((2 : ℝ) ^ j) ^ (3 * ε) *
          (((k * g : ℕ) : ℝ) * N) ^ (3 * ε) * (1 + ‖(ε : ℂ) + t * I‖) ^ 4 * Bw *
          (Q ^ 2 * k * T * D₀ / (g * N)) +
        (#(allPrim B₀) : ℝ) * (Kp * (Q * k) * (1 + k * r₀ * B₀ * Q) * B₀ * (k * g * N ^ 4)) *
          (Cf * T / T ^ n / Λ ^ n) * (#(pairs N) : ℝ)) * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by
  obtain ⟨Cn₀, hCn₀, hnear⟩ := exists_near_piece_le hε hε1
  obtain ⟨Cf, hCf, hfar⟩ := norm_pieceP_far w n
  obtain ⟨Kp, hKp, hterm⟩ := norm_pieceTerm_le hε hε1
  obtain ⟨K₁, hK₁, hφ⟩ := div_totient_le_rpow hε hε1
  refine ⟨16 * K₁ * Cn₀, Cf, Kp, by positivity, hCf, hKp, ?_⟩
  intro T Bw hT hB Q k g d r₀ hQ hk hd hg hr₀ A N n₁ n₂ B₀ i j t hN n₁0 n₂0 hA hNM hrB hjB
    Λ Kc D₀ hΛ hD₀ hKc hΔ
  have hT0 : 0 < T := by linarith
  have hQ0 : 0 < Q := by linarith
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hr' : (1 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  have hd0 : d ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hd; omega
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hdg : (d : ℝ) ≤ g := by exact_mod_cast Nat.le_of_dvd (by omega) hd
  set S := ∑ u ∈ pairs N, ‖A u‖ ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ ↦ by positivity
  set Kt := Kp * (Q * k) * (1 + k * r₀ * B₀ * Q) * B₀ * (k * g * N ^ 4) with hKt
  have hKt0 : 0 ≤ Kt := by
    rw [hKt]; lift Q to NNReal using hQ0.le; lift N to NNReal using hN.le; positivity
  set Enear := 16 * K₁ * Cn₀ * ((Nat.clog 2 B₀ + 1 : ℕ) : ℝ) * (((g * k * B₀ : ℕ) : ℝ)) ^ ε *
    ((2 : ℝ) ^ j) ^ (3 * ε) * (((k * g : ℕ) : ℝ) * N) ^ (3 * ε) * (1 + ‖(ε : ℂ) + t * I‖) ^ 4 * Bw *
    (Q ^ 2 * k * T * D₀ / (g * N)) with hEnear
  set Efar := (#(allPrim B₀) : ℝ) * Kt * (Cf * T / T ^ n / Λ ^ n) * (#(pairs N) : ℝ) with hEfar
  have hEn0 : 0 ≤ Enear := by
    rw [hEnear]; lift Q to NNReal using hQ0.le; lift N to NNReal using hN.le
    lift T to NNReal using hT0.le; lift Bw to NNReal using hBw; lift D₀ to NNReal using hD₀
    lift Cn₀ to NNReal using hCn₀; positivity
  have hEf0 : 0 ≤ Efar := by
    rw [hEfar]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hKt0)
      (div_nonneg (div_nonneg (mul_nonneg hCf hT0.le) (pow_nonneg hT0.le _))
        (pow_nonneg hΛ.le _))) (by positivity)
  suffices h : ‖pieceP w Q T ε k g d r₀ A N B₀ i j t‖ ≤ Enear * S ∨
      ‖pieceP w Q T ε k g d r₀ A N B₀ i j t‖ ≤ Efar * S by
    rcases h with h | h
    · exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hEf0) hS0)
    · exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hEn0) hS0)
  by_cases hF : ∀ u ∈ pairs N, ∀ v ∈ pairs N, A u ≠ 0 → A v ≠ 0 → v.1 * u.2 < u.1 * v.2 →
      omega0 (2 * ((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / 2 ^ j) ≠ 0 →
      omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) ≠ 0 → Λ < |logRatio u v|
  · right
    have h := hfar Q T ε k g d r₀ A N B₀ i j t Λ Kt hT0 hΛ hKt0
      (fun x hx u hu v hv ↦ hterm Q k g d r₀ j t N B₀ hQ hk hg hr₀ x hx u hu v hv) hF
    refine h.trans (le_of_eq ?_)
    rw [hEfar]; ring
  left
  push_neg at hF
  obtain ⟨u, hu, v, hv, hAu, hAv, hlt, hj, hi, hlog⟩ := hF
  obtain ⟨hM1, hM2, hV1, hV12, hVΛ⟩ := near_facts n₁0 n₂0 hA hAu hAv hlt hj hi hlog
  set M : ℝ := 2 ^ i / 2 with hM
  set V : ℝ := 2 ^ j / 2 with hV
  have hM0 : 0 < M := by positivity
  have hV0 : 0 < V := by positivity
  by_cases hr : 4 * 2 ^ j / (k * Q) < (r₀ : ℝ)
  · rw [pieceP_eq_zero_of_large w Q T ε hr, norm_zero]
    exact mul_nonneg hEn0 hS0
  push_neg at hr
  set Mc : ℕ := ⌊4 * 2 ^ j / (k * Q * r₀)⌋₊ with hMcdef
  have hkQr : (0 : ℝ) < k * Q * r₀ := by positivity
  have hMc1 : 1 ≤ Mc := by
    rw [hMcdef]
    refine Nat.le_floor ?_
    rw [Nat.cast_one, le_div_iff₀ hkQr, one_mul]
    rw [le_div_iff₀ (by positivity)] at hr
    linarith
  have hMcle : (Mc : ℝ) ≤ 4 * 2 ^ j / (k * Q * r₀) := Nat.floor_le (by positivity)
  have hMcV : (Mc : ℝ) ≤ 8 * V / (k * Q * r₀) := by
    rw [hV]; convert hMcle using 2; ring
  have hMcB : Mc ≤ B₀ := by
    have : (Mc : ℝ) ≤ B₀ := by
      refine hMcle.trans (le_trans ?_ hjB)
      rw [div_le_div_iff₀ hkQr (by positivity)]
      have : (4 * 2 ^ j : ℝ) * (k * Q) ≤ 4 * 2 ^ j * (k * Q * r₀) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hr') (by positivity)
      linarith
    exact_mod_cast this
  have hMc' : ∀ c : ℕ, ((r₀ * c : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) → c ≤ Mc := by
    intro c hc
    rw [hMcdef]
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hkQr]
    rw [le_div_iff₀ (by positivity)] at hc
    push_cast at hc
    linarith
  set sb : ℝ := 4 * T + 2 * Real.pi + 2 * Real.pi * (M / V) with hsb
  have hs4 : 4 * T ≤ sb := by
    have : 0 ≤ 2 * Real.pi * (M / V) := by positivity
    have := Real.pi_pos
    linarith
  have hsc : 2 * Real.pi / min (V / M) 1 ≤ sb := by
    have hpi := Real.pi_pos
    rcases le_total (V / M) 1 with h | h
    · rw [min_eq_left h, div_div_eq_mul_div, mul_div_assoc]
      have : 0 ≤ 4 * T + 2 * Real.pi := by positivity
      linarith
    · rw [min_eq_right h, div_one]
      have : 0 ≤ 2 * Real.pi * (M / V) := by positivity
      linarith
  have hsb1 : 1 ≤ 2 * sb := by linarith
  set D : ℝ := D₀ / ((g : ℝ) / d) with hD
  have hD0 : 0 ≤ D := by positivity
  have hY : ∀ b : ℕ, b < Nat.clog 2 Mc + 1 → YoungBound allΘ (2 ^ b) (d * k * r₀) (2 * sb) N D := by
    intro b hb
    refine hΔ _ _ _ _ (by rw [le_div_iff₀ (by positivity)]; linarith) (one_le_pow₀ (by norm_num))
      hsb1 (Nat.mul_pos (Nat.mul_pos hd1 hk) hr₀) (div_le_self (by positivity) hd') ?_
    refine le_trans ?_ hKc
    have := near_constraint (g := g) hd1 hk hr₀ hQ hT hΛ.le hM0 hV0 hMc1 hMcV hb hV12 hVΛ hM2
    exact this
  have hb := hnear w T Bw hT0 hB Q k g d r₀ hQ hk hd (by omega) hr₀ A N B₀ i j Mc t hN.le hMcB hMc'
    sb D hD0 hs4 hsc hY
  refine hb.trans ?_
  -- the size computation
  set ℓ : ℕ := d * k * r₀ with hℓ
  have hℓ0 : ℓ ≠ 0 := by positivity
  have hφ0 : (0 : ℝ) < ℓ.totient := Nat.cast_pos.2 (Nat.totient_pos.2 (by omega))
  have hℓφ := hφ ℓ hℓ0
  have hℓB : (ℓ : ℝ) ^ ε ≤ (((g * k * B₀ : ℕ) : ℝ)) ^ ε := by
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hε.le
    rw [hℓ]; push_cast
    have : (r₀ : ℝ) ≤ B₀ := by exact_mod_cast hrB
    gcongr
  have hclog : ((Nat.clog 2 Mc + 1 : ℕ) : ℝ) ≤ ((Nat.clog 2 B₀ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.clog_mono_right 2 hMcB)
  have hVj : V ^ (3 * ε) ≤ ((2 : ℝ) ^ j) ^ (3 * ε) :=
    Real.rpow_le_rpow hV0.le (by rw [hV]; linarith [(by positivity : (0 : ℝ) < 2 ^ j)])
      (by positivity)
  have hmin : V ^ (3 * ε - 1) * min (V / M) 1 ≤ V ^ (3 * ε) * (16 / N) := by
    calc V ^ (3 * ε - 1) * min (V / M) 1 ≤ V ^ (3 * ε - 1) * (V / M) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = V ^ (3 * ε) / M := by
          rw [Real.rpow_sub_one hV0.ne']; field_simp
      _ ≤ V ^ (3 * ε) * (16 / N) := by
          rw [div_eq_mul_one_div]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ hM0 hN]
          linarith
  -- `φ(ℓ)⁻¹ (Q² k² r₀) D = (ℓ/φ(ℓ)) Q² k D₀ / g`
  have hcore : (ℓ.totient : ℝ)⁻¹ * (Q ^ 2 * (k : ℝ) ^ 2 * r₀) * D =
      ((ℓ : ℝ) / ℓ.totient) * (Q ^ 2 * k * D₀ / g) := by
    rw [hD, hℓ]; push_cast; field_simp
  have hcore' : ((ℓ : ℝ) / ℓ.totient) * (Q ^ 2 * k * D₀ / g) ≤
      K₁ * (((g * k * B₀ : ℕ) : ℝ)) ^ ε * (Q ^ 2 * k * D₀ / g) := by
    refine mul_le_mul_of_nonneg_right (hℓφ.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left hℓB (by linarith)
  set Z := (1 + ‖(ε : ℂ) + t * I‖) ^ 4 with hZ
  set P := (((k * g : ℕ) : ℝ) * N) ^ (3 * ε) with hP
  have hZ0 : 0 ≤ Z := by positivity
  have hP0 : 0 ≤ P := by positivity
  calc ((Nat.clog 2 Mc + 1 : ℕ) : ℝ) * ((ℓ.totient : ℝ)⁻¹ * ((Q ^ 2 * (k : ℝ) ^ 2 * r₀) *
        V ^ (3 * ε - 1) * (Cn₀ * Z * Bw * (T * min (V / M) 1) * D))) * P * S
      = ((Nat.clog 2 Mc + 1 : ℕ) : ℝ) * (Cn₀ * Z * Bw * T * P * S) *
          (((ℓ.totient : ℝ)⁻¹ * (Q ^ 2 * (k : ℝ) ^ 2 * r₀) * D) *
            (V ^ (3 * ε - 1) * min (V / M) 1)) := by ring
    _ ≤ ((Nat.clog 2 B₀ + 1 : ℕ) : ℝ) * (Cn₀ * Z * Bw * T * P * S) *
          ((K₁ * (((g * k * B₀ : ℕ) : ℝ)) ^ ε * (Q ^ 2 * k * D₀ / g)) *
            (((2 : ℝ) ^ j) ^ (3 * ε) * (16 / N))) := by
        rw [hcore]
        have hW0 : 0 ≤ Cn₀ * Z * Bw * T * P * S :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCn₀ hZ0) hBw) hT0.le) hP0) hS0
        have hX0 : 0 ≤ ((ℓ : ℝ) / ℓ.totient) * (Q ^ 2 * k * D₀ / g) :=
          mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by positivity) hD₀) (by positivity))
        have hY0 : 0 ≤ V ^ (3 * ε - 1) * min (V / M) 1 :=
          mul_nonneg (by positivity) (le_min (by positivity) zero_le_one)
        have hK0 : 0 ≤ K₁ * (((g * k * B₀ : ℕ) : ℝ)) ^ ε * (Q ^ 2 * k * D₀ / g) :=
          mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by positivity) hD₀) (by positivity))
        refine mul_le_mul (mul_le_mul_of_nonneg_right hclog hW0)
          (mul_le_mul hcore' (hmin.trans (mul_le_mul_of_nonneg_right hVj (by positivity))) hY0 hK0)
          (mul_nonneg hX0 hY0) (mul_nonneg (by positivity) hW0)
    _ = Enear * S := by
        rw [hEnear]; ring

section bilin
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

open scoped Classical in
/-- **The bilinear form of `restInf` for one `g`**: the sum over all pieces. -/
theorem exists_bilin_restInf_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (w : YWeight) (n : ℕ) :
    ∃ Cn Cf Kp : ℝ, 0 ≤ Cn ∧ 0 ≤ Cf ∧ 0 < Kp ∧ ∀ (T Bw : ℝ), 1 ≤ T → (∀ x, w.w x ≤ Bw) →
    ∀ (Q : ℝ) (k g : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ g →
    ∀ (A : ℕ × ℕ → ℂ) (N n₁ n₂ : ℝ) (B J Ii : ℕ) (t : ℝ), 0 < N → 0 < n₁ → 0 < n₂ →
    BoxSupp A n₁ n₂ → N ≤ 8 * (n₁ * n₂) → (⌊N⌋₊ : ℝ) * ⌊N⌋₊ ≤ 2 ^ Ii →
    4 * 2 ^ (J + 1) / (k * Q) ≤ B →
    ∀ Lam Kc D₀ : ℝ, 0 < Lam → 0 ≤ D₀ →
    32768 * g * (n₁ * n₂) ^ 2 * (1024 * T * Lam ^ 2 + 1400 * Lam) / (k * Q ^ 2) ≤ Kc →
    (∀ (X R U : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ ℓ → X ≤ g → X * R ^ 2 * ℓ * U ≤ Kc →
      YoungBound allΘ R ℓ U N (D₀ / X)) →
    ‖∑ u ∈ pairs N, ∑ v ∈ pairs N, A u * conj (A v) *
        restInf w Q T ε k B J g (u.1 * v.2) (v.1 * u.2) t‖ ≤
      ((#g.divisors : ℝ) * (J + 2 : ℕ) *
          (#((Icc 1 B).filter fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ k * g) : ℝ) * (Ii + 2 : ℕ)) *
        ((Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) * (((g * k * B : ℕ) : ℝ)) ^ ε *
            ((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * (((k * g : ℕ) : ℝ) * N) ^ (3 * ε) *
            (1 + ‖(ε : ℂ) + t * I‖) ^ 4 * Bw * (Q ^ 2 * k * T * D₀ / (g * N)) +
          (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * g * N ^ 4)) *
            (Cf * T / T ^ n / Lam ^ n) * (#(pairs N) : ℝ)) * ∑ u ∈ pairs N, ‖A u‖ ^ 2) := by
  obtain ⟨Cn, Cf, Kp, hCn, hCf, hKp, hP⟩ := exists_piece_le hε hε1 w n
  refine ⟨Cn, Cf, Kp, hCn, hCf, hKp, ?_⟩
  intro T Bw hT hB Q k g hQ hk hg A N n₁ n₂ B J Ii t hN n₁0 n₂0 hA hNM hI hJB Lam Kc D₀ hLam hD₀ hKc hΔ
  have hT0 : 0 < T := by linarith
  have hQ0 : 0 < Q := by linarith
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  set S := ∑ u ∈ pairs N, ‖A u‖ ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ ↦ by positivity
  set E := (Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) * (((g * k * B : ℕ) : ℝ)) ^ ε *
            ((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * (((k * g : ℕ) : ℝ) * N) ^ (3 * ε) *
            (1 + ‖(ε : ℂ) + t * I‖) ^ 4 * Bw * (Q ^ 2 * k * T * D₀ / (g * N)) +
          (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * g * N ^ 4)) *
            (Cf * T / T ^ n / Lam ^ n) * (#(pairs N) : ℝ)) with hE
  -- each piece
  have hpiece : ∀ d ∈ g.divisors, ∀ j ∈ range (J + 2), ∀ r₀ ∈ Icc 1 B, ∀ i ∈ range (Ii + 2),
      ‖pieceP w Q T ε k g d r₀ A N B i j t‖ ≤
        if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) then E * S else 0 := by
    intro d hd j hj r₀ hr₀ i _
    split_ifs with hsm
    swap
    · rw [pieceP_eq_zero_of_not_smooth w Q T ε d hsm, norm_zero]
    obtain ⟨hr1, hrB⟩ := mem_Icc.1 hr₀
    have hj' : j ≤ J + 1 := by have := mem_range.1 hj; omega
    have hpow : (2 : ℝ) ^ j ≤ 2 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) hj'
    have hjB : 4 * 2 ^ j / (k * Q) ≤ (B : ℝ) :=
      le_trans (div_le_div_of_nonneg_right (by linarith) (by positivity)) hJB
    refine (hP T Bw hT hB Q k g d r₀ hQ hk (Nat.dvd_of_mem_divisors hd) hg hr1 A N n₁ n₂ B i j t
      hN n₁0 n₂0 hA hNM hrB hjB Lam Kc D₀ hLam hD₀ hKc hΔ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hS0
    have hrB' : (r₀ : ℝ) ≤ B := by exact_mod_cast hrB
    have hkQ : (0 : ℝ) ≤ k * Q := by positivity
    refine add_le_add ?_ ?_
    · have h1 : ((2 : ℝ) ^ j) ^ (3 * ε) ≤ ((2 : ℝ) ^ (J + 1)) ^ (3 * ε) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)
      have h0 : 0 ≤ Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) * (((g * k * B : ℕ) : ℝ)) ^ ε := by positivity
      have h2 : 0 ≤ (((k * g : ℕ) : ℝ) * N) ^ (3 * ε) * (1 + ‖(ε : ℂ) + t * I‖) ^ 4 * Bw *
          (Q ^ 2 * k * T * D₀ / (g * N)) := by
        lift N to NNReal using hN.le; lift T to NNReal using hT0.le; lift Bw to NNReal using hBw
        lift D₀ to NNReal using hD₀; positivity
      have := mul_le_mul_of_nonneg_left h1 h0
      have := mul_le_mul_of_nonneg_right this h2
      calc _ = Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) * (((g * k * B : ℕ) : ℝ)) ^ ε *
            ((2 : ℝ) ^ j) ^ (3 * ε) * ((((k * g : ℕ) : ℝ) * N) ^ (3 * ε) *
            (1 + ‖(ε : ℂ) + t * I‖) ^ 4 * Bw * (Q ^ 2 * k * T * D₀ / (g * N))) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    · have hf : 0 ≤ Cf * T / T ^ n / Lam ^ n :=
        div_nonneg (div_nonneg (mul_nonneg hCf hT0.le) (pow_nonneg hT0.le _)) (pow_nonneg hLam.le _)
      have h1 : (1 : ℝ) + k * r₀ * B * Q ≤ 1 + k * B * B * Q := by
        have : (k : ℝ) * r₀ * B * Q ≤ k * B * B * Q := by
          have : (k : ℝ) * r₀ ≤ k * B := mul_le_mul_of_nonneg_left hrB' (by positivity)
          have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg B)
          exact mul_le_mul_of_nonneg_right this hQ0.le
        linarith
      have h0 : 0 ≤ Kp * (Q * k) := mul_nonneg hKp.le (by positivity)
      have h3 : 0 ≤ (B : ℝ) * (k * g * N ^ 4) := by lift N to NNReal using hN.le; positivity
      have h4 := mul_le_mul_of_nonneg_left h1 h0
      have h5 := mul_le_mul_of_nonneg_right h4 h3
      have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (#(allPrim B)))
      have h7 := mul_le_mul_of_nonneg_right h6 (mul_nonneg hf (Nat.cast_nonneg (#(pairs N))))
      calc _ = (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * r₀ * B * Q) * ((B : ℝ) * (k * g * N ^ 4))) *
            (Cf * T / T ^ n / Lam ^ n * (#(pairs N) : ℝ)) := by ring
        _ ≤ (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * B * B * Q) * ((B : ℝ) * (k * g * N ^ 4))) *
            (Cf * T / T ^ n / Lam ^ n * (#(pairs N) : ℝ)) := h7
        _ = _ := by ring
  rw [bilin_restInf_eq w Q T ε k B J g A N Ii hI t]
  refine (norm_sum_le _ _).trans ?_
  have hd : ∀ d ∈ g.divisors, ‖(μ d : ℂ) * ∑ j ∈ range (J + 2), ∑ r₀ ∈ Icc 1 B,
      ∑ i ∈ range (Ii + 2), pieceP w Q T ε k g d r₀ A N B i j t‖ ≤
      (J + 2 : ℕ) * (#((Icc 1 B).filter fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ k * g) : ℝ) *
        (Ii + 2 : ℕ) * (E * S) := by
    intro d hd
    rw [norm_mul]
    have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
    refine (mul_le_of_le_one_left (norm_nonneg _) hμ).trans ?_
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ range (J + 2), ‖∑ r₀ ∈ Icc 1 B, ∑ i ∈ range (Ii + 2),
        pieceP w Q T ε k g d r₀ A N B i j t‖ ≤
        (#((Icc 1 B).filter fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ k * g) : ℝ) *
          (Ii + 2 : ℕ) * (E * S) := by
      intro j hj
      refine (norm_sum_le _ _).trans ?_
      calc ∑ r₀ ∈ Icc 1 B, ‖∑ i ∈ range (Ii + 2), pieceP w Q T ε k g d r₀ A N B i j t‖
          ≤ ∑ r₀ ∈ Icc 1 B, (if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) then
              ((Ii + 2 : ℕ) : ℝ) * (E * S) else 0) := by
            refine sum_le_sum fun r₀ hr₀ ↦ (norm_sum_le _ _).trans ?_
            refine (sum_le_sum fun i hi ↦ hpiece d hd j hj r₀ hr₀ i hi).trans ?_
            rw [sum_const, card_range, nsmul_eq_mul]
            split_ifs <;> simp
        _ = _ := by
            rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
  refine (sum_le_sum hd).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul]
  push_cast; ring

end bilin

end Young.Hybrid
