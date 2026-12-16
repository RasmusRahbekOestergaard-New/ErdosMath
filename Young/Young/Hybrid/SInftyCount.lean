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

end Young.Hybrid
