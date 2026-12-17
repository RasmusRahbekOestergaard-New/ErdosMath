/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SInftyNear

/-!
# `H_∞` as a sum of pieces (blueprint, Prop. 5.5 Steps 8–9)

For fixed `g = g₁g₂` and reduced coefficients `A` on `pairs N`, the bilinear form
`Σ_{u,v} A_u \bar{A_v} restInf(g, u₁v₂, v₁u₂, t)` is `Σ_{d | g} μ(d) Σ_{j, r₀, i} P(d, j, r₀, i)`,
where `P` carries the `m₂`-range `ω₀(2m₂/2^i)` (`bilin_restInf_eq`). Each `P` is either a near
piece (bounded in `SInftyNear`) or a far piece, where `ŵ` is small.
-/

open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid

open scoped Classical in
/-- The piece `P(d, j, r₀, i)`. -/
noncomputable def pieceP (w : YWeight) (Q T ε : ℝ) (k g d r₀ : ℕ) (A : ℕ × ℕ → ℂ) (N : ℝ)
    (B₀ i j : ℕ) (t : ℝ) : ℂ :=
  ∑ x ∈ allPrim B₀, ∑ u ∈ pairs N, ∑ v ∈ pairs N,
    A u * conj (A v) *
      ((if v.1 * u.2 < u.1 * v.2 then
          wHat w T (Real.log ((u.1 * v.2 : ℕ) : ℝ) - Real.log ((v.1 * u.2 : ℕ) : ℝ)) else 0) *
        (if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧
            Nat.Coprime x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) ∧
            ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
          indC (u.1 * v.2) (v.1 * u.2) (d * k * r₀) *
            (x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))) *
            (omega0 (2 * ((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / 2 ^ j) : ℂ) *
            ((x.1.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ)) *
            lineInf (2 * (((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / (k * r₀ * x.1 * Q))) ε x.1
              (k * g * ((u.1 * v.2) * (v.1 * u.2))) t
        else 0)) * (omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) : ℂ)

open scoped Classical in
/-- **The bilinear form of `restInf` as a sum of pieces**, when `m₂ ≤ ⌊N⌋² ≤ 2^I`. -/
theorem bilin_restInf_eq (w : YWeight) (Q T ε : ℝ) (k B J g : ℕ) (A : ℕ × ℕ → ℂ) (N : ℝ)
    (I : ℕ) (hI : (⌊N⌋₊ : ℝ) * ⌊N⌋₊ ≤ 2 ^ I) (t : ℝ) :
    ∑ u ∈ pairs N, ∑ v ∈ pairs N, A u * conj (A v) *
        restInf w Q T ε k B J g (u.1 * v.2) (v.1 * u.2) t =
      ∑ d ∈ g.divisors, (μ d : ℂ) * ∑ j ∈ range (J + 2), ∑ r₀ ∈ Icc 1 B, ∑ i ∈ range (I + 2),
        pieceP w Q T ε k g d r₀ A N B i j t := by
  -- insert the `m₂`-partition
  have hpart : ∀ u ∈ pairs N, ∀ v ∈ pairs N,
      ∑ i ∈ range (I + 2), (omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) : ℂ) = 1 := by
    intro u hu v hv
    obtain ⟨hu1, hu2, hu3⟩ := mem_pairs hu
    obtain ⟨hv1, hv2, hv3⟩ := mem_pairs hv
    have hvN : (v.1 : ℝ) ≤ ⌊N⌋₊ := by
      have : v.1 ≤ ⌊N⌋₊ := Nat.le_floor (by
        have : (v.1 : ℝ) ≤ v.1 * v.2 := by
          have : (1 : ℝ) ≤ v.2 := by exact_mod_cast hv2
          nlinarith
        push_cast at hv3; linarith)
      exact_mod_cast this
    have huN : (u.2 : ℝ) ≤ ⌊N⌋₊ := by
      have : u.2 ≤ ⌊N⌋₊ := Nat.le_floor (by
        have : (u.2 : ℝ) ≤ u.1 * u.2 := by
          have : (1 : ℝ) ≤ u.1 := by exact_mod_cast hu1
          nlinarith
        push_cast at hu3; linarith)
      exact_mod_cast this
    have h1 : (1 / 2 : ℝ) ≤ ((v.1 * u.2 : ℕ) : ℝ) := by
      have : 1 ≤ v.1 * u.2 := Nat.mul_pos hv1 hu2
      have : (1 : ℝ) ≤ ((v.1 * u.2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h2 : ((v.1 * u.2 : ℕ) : ℝ) ≤ 2 ^ I := by
      push_cast
      exact (mul_le_mul hvN huN (by positivity) (by positivity)).trans hI
    rw [← Complex.ofReal_one, ← sum_omega0_eq_one h1 h2]
    push_cast
    rfl
  have e : ∀ u ∈ pairs N, ∀ v ∈ pairs N, A u * conj (A v) *
      restInf w Q T ε k B J g (u.1 * v.2) (v.1 * u.2) t =
      ∑ d ∈ g.divisors, (μ d : ℂ) * ∑ j ∈ range (J + 2), ∑ r₀ ∈ Icc 1 B,
        ∑ i ∈ range (I + 2), ∑ x ∈ allPrim B,
          A u * conj (A v) *
            ((if v.1 * u.2 < u.1 * v.2 then
                wHat w T (Real.log ((u.1 * v.2 : ℕ) : ℝ) - Real.log ((v.1 * u.2 : ℕ) : ℝ))
              else 0) *
              (if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧
                  Nat.Coprime x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) ∧
                  ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
                indC (u.1 * v.2) (v.1 * u.2) (d * k * r₀) *
                  (x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))) *
                  (omega0 (2 * ((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / 2 ^ j) : ℂ) *
                  ((x.1.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ)) *
                  lineInf (2 * (((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / (k * r₀ * x.1 * Q))) ε x.1
                    (k * g * ((u.1 * v.2) * (v.1 * u.2))) t
              else 0)) * (omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) : ℂ) := by
    intro u hu v hv
    have hp := hpart u hu v hv
    have hi : ∀ (F : (Σ j : ℕ, DirichletCharacter ℂ j) → ℂ),
        ∑ i ∈ range (I + 2), ∑ x ∈ allPrim B, F x *
          (omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) : ℂ) = ∑ x ∈ allPrim B, F x := fun F ↦ by
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← mul_sum, hp, mul_one]
    simp_rw [hi]
    unfold restInf hrShift
    split_ifs with hm
    · simp only [mul_sum]
      refine sum_congr rfl fun d _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun r _ ↦
        sum_congr rfl fun x _ ↦ by ring
    · simp
  rw [sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ e u hu v hv]
  unfold pieceP
  simp only [mul_sum]
  conv_lhs => enter [2, u]; rw [sum_comm]
  conv_lhs => rw [sum_comm]
  conv_lhs => enter [2, d, 2, u]; rw [sum_comm]
  conv_lhs => enter [2, d]; rw [sum_comm]
  conv_lhs => enter [2, d, 2, j, 2, u]; rw [sum_comm]
  conv_lhs => enter [2, d, 2, j]; rw [sum_comm]
  conv_lhs => enter [2, d, 2, j, 2, r, 2, u]; rw [sum_comm]
  conv_lhs => enter [2, d, 2, j, 2, r]; rw [sum_comm]
  conv_lhs => enter [2, d, 2, j, 2, r, 2, i, 2, u]; rw [sum_comm]
  conv_lhs => enter [2, d, 2, j, 2, r, 2, i]; rw [sum_comm]

open scoped Classical in
/-- **The size of the `c`-weight**: `|κ(c)| ≤ K Q²k²r₀ V^{3ε−1}`, `V = 2^j/2`. -/
theorem norm_kappaInf_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : ℝ) (k g r₀ j : ℕ) (t : ℝ) (c : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ r₀ →
      ‖kappaInf Q ε k g r₀ j t c‖ ≤
        K * (Q ^ 2 * (k : ℝ) ^ 2 * r₀) * ((2 : ℝ) ^ j / 2) ^ (3 * ε - 1) := by
  obtain ⟨K₁, hK₁, h₁⟩ := div_totient_le_rpow hε hε1
  obtain ⟨K₂, hK₂, h₂⟩ := norm_nuFac_le hε
  refine ⟨32 * K₁ * K₂, by positivity, ?_⟩
  intro Q k g r₀ j t c hQ hk hr₀
  have hV : (0 : ℝ) < 2 ^ j / 2 := by positivity
  set V : ℝ := 2 ^ j / 2 with hVdef
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr₀' : (1 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  have hRHS : 0 ≤ 32 * K₁ * K₂ * (Q ^ 2 * (k : ℝ) ^ 2 * r₀) * V ^ (3 * ε - 1) := by positivity
  unfold kappaInf
  split_ifs with h
  swap
  · rw [norm_zero]; exact hRHS
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp only [Nat.totient_zero, Nat.cast_zero, inv_zero, zero_mul, norm_zero]; exact hRHS
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hφ : (0 : ℝ) < c.totient := Nat.cast_pos.2 (Nat.totient_pos.2 hc)
  -- `c ≤ 8V`
  have hcV : (c : ℝ) ≤ 8 * V := by
    have h2 := h.2
    push_cast at h2
    have e : 4 * 2 ^ j / (k * Q) = 8 * V / (k * Q) := by rw [hVdef]; ring
    rw [e, le_div_iff₀ (by positivity)] at h2
    nlinarith [mul_le_mul hr₀' (le_refl (c : ℝ)) (by linarith) (by linarith),
      mul_le_mul (mul_le_mul hk' hQ (by linarith) (by linarith)) (le_refl (r₀ * (c : ℝ)))
        (by positivity) (by positivity)]
  have hs : ε ≤ ((ε : ℂ) + t * I).re := by simp
  have e1 : ‖(c.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ)‖ = (Q * k / 2) / c.totient := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    ring
  have hy : (0 : ℝ) < 2 / (k * r₀ * c * Q) := by positivity
  have e2 : ‖(((2 / (k * r₀ * c * Q) : ℝ) : ℂ) ^ ((ε : ℂ) + t * I - 1))‖ =
      (2 / (k * r₀ * c * Q)) ^ (ε - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp
  have e3 : ‖((((2 : ℝ) ^ j / 2 : ℝ)) : ℂ) ^ ((ε : ℂ) + t * I - 1)‖ = V ^ (ε - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hV]; simp
  have b1 : (Q * k / 2) / c.totient ≤ (Q * k / 2) * (K₁ * (c : ℝ) ^ ε / c) := by
    have := h₁ c hc.ne'
    rw [div_le_iff₀ hφ] at this
    rw [div_le_iff₀ hφ]
    have : (Q * k / 2) * (K₁ * (c : ℝ) ^ ε / c) * c.totient =
        (Q * k / 2) * (K₁ * (c : ℝ) ^ ε * c.totient / c) := by ring
    rw [this]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [le_div_iff₀ hc0]; linarith
  have b2 : (2 / (k * r₀ * c * Q)) ^ (ε - 1) ≤ k * r₀ * c * Q := by
    rw [Real.rpow_sub_one hy.ne']
    have hy2 : 2 / (k * r₀ * c * Q) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul (mul_le_mul (mul_le_mul hk' hr₀' (by norm_num) (by linarith)) hc'
        (by norm_num) (by positivity)) hQ (by norm_num) (by positivity)]
    have hpow : (2 / (k * r₀ * c * Q)) ^ ε ≤ 2 := by
      calc (2 / (k * r₀ * c * Q)) ^ ε ≤ 2 ^ ε := Real.rpow_le_rpow hy.le hy2 hε.le
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
        _ = 2 := Real.rpow_one 2
    calc (2 / (k * r₀ * c * Q)) ^ ε / (2 / (k * r₀ * c * Q)) ≤ 2 / (2 / (k * r₀ * c * Q)) :=
          div_le_div_of_nonneg_right hpow hy.le
      _ = k * r₀ * c * Q := by field_simp
  have b3 : ‖nuFac c ((ε : ℂ) + t * I)‖ ≤ K₂ * (c : ℝ) ^ ε := h₂ c hc.ne' _ hs
  have b4 : (c : ℝ) ^ ε * (c : ℝ) ^ ε ≤ 64 * V ^ (2 * ε) := by
    have h8 : (c : ℝ) ^ ε ≤ 8 * V ^ ε := by
      calc (c : ℝ) ^ ε ≤ (8 * V) ^ ε := Real.rpow_le_rpow hc0.le hcV hε.le
        _ = 8 ^ ε * V ^ ε := Real.mul_rpow (by norm_num) hV.le
        _ ≤ 8 ^ (1 : ℝ) * V ^ ε := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1) (Real.rpow_nonneg hV.le ε)
        _ = 8 * V ^ ε := by rw [Real.rpow_one]
    have e : V ^ (2 * ε) = V ^ ε * V ^ ε := by
      rw [← Real.rpow_add hV]; ring_nf
    rw [e]
    have := Real.rpow_nonneg hc0.le ε
    nlinarith [Real.rpow_nonneg hV.le ε]
  have e4 : V ^ (2 * ε) * V ^ (ε - 1) = V ^ (3 * ε - 1) := by
    rw [← Real.rpow_add hV]; ring_nf
  rw [norm_mul, e1, norm_mul, norm_mul, e2, e3]
  calc (Q * k / 2) / c.totient * ((2 / (k * r₀ * c * Q)) ^ (ε - 1) *
        ‖nuFac c ((ε : ℂ) + t * I)‖ * V ^ (ε - 1))
      ≤ (Q * k / 2) * (K₁ * (c : ℝ) ^ ε / c) * ((k * r₀ * c * Q) * (K₂ * (c : ℝ) ^ ε) *
          V ^ (ε - 1)) := by
        gcongr
    _ = (K₁ * K₂ / 2) * (Q ^ 2 * (k : ℝ) ^ 2 * r₀) * ((c : ℝ) ^ ε * (c : ℝ) ^ ε) *
          V ^ (ε - 1) := by
        field_simp
    _ ≤ (K₁ * K₂ / 2) * (Q ^ 2 * (k : ℝ) ^ 2 * r₀) * (64 * V ^ (2 * ε)) * V ^ (ε - 1) := by
        gcongr
    _ = 32 * K₁ * K₂ * (Q ^ 2 * (k : ℝ) ^ 2 * r₀) * V ^ (3 * ε - 1) := by
        rw [← e4]; ring


open scoped Classical in
/-- The `c`-weighted inner term of a piece (the `x`-summand without the `ŵ`-factor). -/
noncomputable def pieceTerm (Q ε : ℝ) (k g d r₀ : ℕ) (j : ℕ) (t : ℝ)
    (x : Σ j : ℕ, DirichletCharacter ℂ j) (u v : ℕ × ℕ) : ℂ :=
  if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧
      Nat.Coprime x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) ∧
      ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
    indC (u.1 * v.2) (v.1 * u.2) (d * k * r₀) *
      (x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))) *
      (omega0 (2 * ((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / 2 ^ j) : ℂ) *
      ((x.1.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ)) *
      lineInf (2 * (((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / (k * r₀ * x.1 * Q))) ε x.1
        (k * g * ((u.1 * v.2) * (v.1 * u.2))) t
  else 0

theorem pieceP_eq_term (w : YWeight) (Q T ε : ℝ) (k g d r₀ : ℕ) (A : ℕ × ℕ → ℂ) (N : ℝ)
    (B₀ i j : ℕ) (t : ℝ) :
    pieceP w Q T ε k g d r₀ A N B₀ i j t =
      ∑ x ∈ allPrim B₀, ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        A u * conj (A v) *
          ((if v.1 * u.2 < u.1 * v.2 then
              wHat w T (Real.log ((u.1 * v.2 : ℕ) : ℝ) - Real.log ((v.1 * u.2 : ℕ) : ℝ)) else 0) *
            pieceTerm Q ε k g d r₀ j t x u v) * (omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) : ℂ) :=
  rfl

theorem pieceTerm_eq_zero_of {Q ε : ℝ} {k g d r₀ j : ℕ} {t : ℝ} {x} {u v : ℕ × ℕ}
    (h : omega0 (2 * ((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / 2 ^ j) = 0) :
    pieceTerm Q ε k g d r₀ j t x u v = 0 := by
  unfold pieceTerm; split_ifs <;> simp [h]

/-- **Far pieces**: if every contributing pair has `|log(m₁/m₂)| > Lam`, the piece is small. -/
theorem norm_pieceP_far (w : YWeight) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q T ε : ℝ) (k g d r₀ : ℕ) (A : ℕ × ℕ → ℂ) (N : ℝ) (B₀ i j : ℕ)
      (t Lam Kt : ℝ), 0 < T → 0 < Lam → 0 ≤ Kt →
      (∀ x ∈ allPrim B₀, ∀ u ∈ pairs N, ∀ v ∈ pairs N, ‖pieceTerm Q ε k g d r₀ j t x u v‖ ≤ Kt) →
      (∀ u ∈ pairs N, ∀ v ∈ pairs N, A u ≠ 0 → A v ≠ 0 → v.1 * u.2 < u.1 * v.2 →
        omega0 (2 * ((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / 2 ^ j) ≠ 0 →
        omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) ≠ 0 → Lam < |logRatio u v|) →
      ‖pieceP w Q T ε k g d r₀ A N B₀ i j t‖ ≤
        (#(allPrim B₀) * Kt) * (C * T / T ^ n / Lam ^ n) *
          (#(pairs N) * ∑ u ∈ pairs N, ‖A u‖ ^ 2) := by
  obtain ⟨C, hC, hb⟩ := norm_sum_far_le w n
  refine ⟨C, hC, fun Q T ε k g d r₀ A N B₀ i j t Lam Kt hT hLam hKt hterm hfar ↦ ?_⟩
  set c : ℕ × ℕ → ℕ × ℕ → ℂ := fun u v ↦ if u ∈ pairs N ∧ v ∈ pairs N ∧ v.1 * u.2 < u.1 * v.2 then
    ∑ x ∈ allPrim B₀, pieceTerm Q ε k g d r₀ j t x u v *
      (omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) : ℂ) else 0 with hc
  have hcb : ∀ u v, ‖c u v‖ ≤ #(allPrim B₀) * Kt := by
    intro u v
    simp only [hc]
    split_ifs with huv
    · refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ x ∈ allPrim B₀, Kt := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc _ ≤ Kt * 1 := mul_le_mul (hterm x hx u huv.1 v huv.2.1) (abs_omega0_le _)
                  (abs_nonneg _) hKt
              _ = Kt := mul_one _
        _ = #(allPrim B₀) * Kt := by rw [Finset.sum_const, nsmul_eq_mul]
    · simpa using mul_nonneg (Nat.cast_nonneg _) hKt
  have heq : pieceP w Q T ε k g d r₀ A N B₀ i j t =
      ∑ u ∈ pairs N, ∑ v ∈ pairs N, if Lam < |logRatio u v| then
        c u v * A u * conj (A v) * wHat w T (logRatio u v) else 0 := by
    rw [pieceP_eq_term, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp only [hc]
    by_cases hlt : v.1 * u.2 < u.1 * v.2
    · simp only [hu, hv, hlt, true_and, if_true]
      split_ifs with hLm
      · rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        unfold logRatio; ring
      · refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases h1 : omega0 (2 * ((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / 2 ^ j) = 0
        · rw [pieceTerm_eq_zero_of h1]; ring
        by_cases h2 : omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) = 0
        · rw [h2]; push_cast; ring
        by_cases hAu : A u = 0
        · rw [hAu]; ring
        by_cases hAv : A v = 0
        · rw [hAv]; simp
        exact absurd (hfar u hu v hv hAu hAv hlt h1 h2) hLm
    · simp [hlt]
  rw [heq]
  exact hb T Lam N _ A c hT hLam hcb

theorem pieceP_eq_zero_of_not_smooth (w : YWeight) (Q T ε : ℝ) {k g r₀ : ℕ} (d : ℕ)
    (h : ¬ ∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) (A : ℕ × ℕ → ℂ) (N : ℝ) (B₀ i j : ℕ) (t : ℝ) :
    pieceP w Q T ε k g d r₀ A N B₀ i j t = 0 := by
  unfold pieceP
  refine sum_eq_zero fun x _ ↦ sum_eq_zero fun u _ ↦ sum_eq_zero fun v _ ↦ ?_
  simp [h]

open scoped Classical in
/-- **The near piece bound, with the sizes of `κ` and of the separated coefficients inserted.** -/
theorem exists_near_piece_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T Bw : ℝ), 0 < T → (∀ x, w.w x ≤ Bw) →
    ∀ (Q : ℝ) (k g d r₀ : ℕ), 1 ≤ Q → 1 ≤ k → d ∣ g → g ≠ 0 → 1 ≤ r₀ →
    ∀ (A : ℕ × ℕ → ℂ) (N : ℝ) (B₀ i j Mc : ℕ) (t : ℝ), 0 ≤ N → Mc ≤ B₀ →
    (∀ c : ℕ, ((r₀ * c : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) → c ≤ Mc) →
    ∀ sb D : ℝ, 0 ≤ D → 4 * T ≤ sb → 2 * Real.pi / min ((2 ^ j / 2) / (2 ^ i / 2)) 1 ≤ sb →
    (∀ b : ℕ, b < Nat.clog 2 Mc + 1 → YoungBound allΘ (2 ^ b) (d * k * r₀) (2 * sb) N D) →
    ‖pieceP w Q T ε k g d r₀ A N B₀ i j t‖ ≤
      (Nat.clog 2 Mc + 1 : ℕ) * (((d * k * r₀).totient : ℝ)⁻¹ *
        ((Q ^ 2 * (k : ℝ) ^ 2 * r₀) * ((2 : ℝ) ^ j / 2) ^ (3 * ε - 1) *
          (C * (1 + ‖(ε : ℂ) + t * I‖) ^ 4 * Bw * (T * min ((2 ^ j / 2) / (2 ^ i / 2)) 1) * D))) *
        (((k * g : ℕ) : ℝ) * N) ^ (3 * ε) * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hnear⟩ := exists_near_bound
  obtain ⟨Kκ, hKκ, hκ⟩ := norm_kappaInf_le hε hε1
  obtain ⟨K₃, hK₃, h₃⟩ := sum_sepCoeff_le hε
  refine ⟨Kκ * C₁ * K₃, by positivity, ?_⟩
  intro w T Bw hT hB Q k g d r₀ hQ hk hd hg hr₀ A N B₀ i j Mc t hN0 hMc hMc' sb D hD hs4 hsc hY
  have hk0 : k ≠ 0 := by omega
  have hd0 : d ≠ 0 := by rintro rfl; exact hg (zero_dvd_iff.1 hd)
  by_cases hsm : ∀ p, p.Prime → p ∣ r₀ → p ∣ k * g
  swap
  · rw [pieceP_eq_zero_of_not_smooth w Q T ε d hsm, norm_zero]
    have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
    have : (0 : ℝ) ≤ min ((2 : ℝ) ^ j / 2 / (2 ^ i / 2)) 1 := le_min (by positivity) zero_le_one
    lift T to NNReal using hT.le
    lift D to NNReal using hD
    lift Bw to NNReal using hBw
    lift C₁ to NNReal using hC₁
    lift N to NNReal using hN0
    positivity
  have hℓ : 0 < d * k * r₀ := by positivity
  have hQ0 : (0 : ℝ) < Q := by linarith
  have e := near_piece_eq w hQ0 hε (T := T) (d := d) hk0 hg (by omega) hsm A N B₀ i j t
  have hb := hnear w T Bw hT hB Q ε hε (by linarith) k g d r₀ hk0 hd hg hsm hℓ A N B₀ i j Mc t
    hMc hMc' _ (fun c ↦ hκ Q k g r₀ j t c hQ hk hr₀) sb D hD hs4 hsc hY _
    (h₃ A (k * g) (by positivity) N _ (by simp))
  have hP : pieceP w Q T ε k g d r₀ A N B₀ i j t = _ := e
  rw [hP]
  refine hb.trans (le_of_eq ?_)
  ring

theorem rpow_sub_one_le_one_add_inv {X ε : ℝ} (hX : 0 < X) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    X ^ (ε - 1) ≤ 1 + X⁻¹ := by
  rcases le_or_gt 1 X with h | h
  · have := Real.rpow_le_one_of_one_le_of_nonpos h (by linarith : ε - 1 ≤ 0)
    have : 0 ≤ X⁻¹ := by positivity
    linarith
  · have h2 := Real.rpow_le_rpow_of_exponent_ge hX h.le (by linarith : (-1 : ℝ) ≤ ε - 1)
    rw [Real.rpow_neg_one] at h2
    linarith

/-- A crude polynomial bound for the inner term of a piece (used for the far pieces). -/
theorem norm_pieceTerm_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : ℝ) (k g d r₀ j : ℕ) (t : ℝ) (N : ℝ) (B₀ : ℕ), 1 ≤ Q → 1 ≤ k →
      1 ≤ g → 1 ≤ r₀ → ∀ x ∈ allPrim B₀, ∀ u ∈ pairs N, ∀ v ∈ pairs N,
      ‖pieceTerm Q ε k g d r₀ j t x u v‖ ≤
        K * (Q * k) * (1 + k * r₀ * B₀ * Q) * B₀ * (k * g * N ^ 4) := by
  obtain ⟨K, hK, hL⟩ := norm_lineInf_le hε
  refine ⟨K, hK, fun Q k g d r₀ j t N B₀ hQ hk hg hr₀ x hx u hu v hv ↦ ?_⟩
  obtain ⟨⟨hx1, hxB⟩, -⟩ := mem_allPrim.1 hx
  obtain ⟨hu1, hu2, hu3⟩ := mem_pairs hu
  obtain ⟨hv1, hv2, hv3⟩ := mem_pairs hv
  have hN : 1 ≤ N := by
    have : (1 : ℝ) ≤ (u.1 : ℝ) * u.2 := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hu1)
      (by exact_mod_cast hu2)
    linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hr' : (1 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  have hx1' : (1 : ℝ) ≤ x.1 := by exact_mod_cast hx1
  have hxB' : (x.1 : ℝ) ≤ B₀ := by exact_mod_cast hxB
  have hB' : (1 : ℝ) ≤ B₀ := hx1'.trans hxB'
  have hRHS : 0 ≤ K * (Q * k) * (1 + k * r₀ * B₀ * Q) * B₀ * (k * g * N ^ 4) := by positivity
  unfold pieceTerm
  split_ifs with h
  swap
  · simpa using hRHS
  set D : ℕ := u.1 * v.2 - v.1 * u.2 with hD
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · rw [hD0, omega0_eq_zero (by simp)]; simpa using hRHS
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hDpos
  -- the elementary factors
  have hind : ‖indC (u.1 * v.2) (v.1 * u.2) (d * k * r₀)‖ ≤ 1 := by
    unfold indC; split_ifs <;> simp
  have hchi : ‖x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_one₀ (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
      (DirichletCharacter.norm_le_one _ _)
  have hom : ‖(omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_omega0_le _
  have hphi : ‖(x.1.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ)‖ ≤ Q * k := by
    have ht : (1 : ℝ) ≤ x.1.totient := by
      exact_mod_cast Nat.totient_pos.2 (by omega)
    rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    calc (x.1.totient : ℝ)⁻¹ * (Q * k / 2) ≤ 1 * (Q * k / 2) :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ ht) (by positivity)
      _ ≤ Q * k := by
          have : 0 ≤ Q * k := mul_nonneg (by linarith) (by linarith)
          linarith
  -- the line factor
  set X : ℝ := 2 * ((D : ℝ) / (k * r₀ * x.1 * Q)) with hX
  have hX0 : 0 < X := by positivity
  have hm1 : ((u.1 * v.2 : ℕ) : ℝ) ≤ N ^ 2 := by
    push_cast
    have h1 : (u.1 : ℝ) ≤ N := (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast hu2)).trans hu3
    have h2 : (v.2 : ℝ) ≤ N := (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast hv1)).trans hv3
    rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by linarith)
  have hm2 : ((v.1 * u.2 : ℕ) : ℝ) ≤ N ^ 2 := by
    push_cast
    have h1 : (v.1 : ℝ) ≤ N := (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast hv2)).trans hv3
    have h2 : (u.2 : ℝ) ≤ N := (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast hu1)).trans hu3
    rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by linarith)
  have hline : ‖lineInf X ε x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) t‖ ≤
      K * ((1 + k * r₀ * B₀ * Q) * B₀ * (k * g * N ^ 4)) := by
    have hd0 : k * g * ((u.1 * v.2) * (v.1 * u.2)) ≠ 0 := by
      have : 0 < u.1 * v.2 := by positivity
      have : 0 < v.1 * u.2 := by positivity
      positivity
    refine (hL X hX0 x.1 _ (by omega) hd0 t).trans ?_
    have e1 : X ^ (ε - 1) ≤ 1 + k * r₀ * B₀ * Q := by
      refine (rpow_sub_one_le_one_add_inv hX0 hε hε1).trans ?_
      have : X⁻¹ ≤ k * r₀ * B₀ * Q := by
        rw [hX, inv_le_iff_one_le_mul₀ (by positivity)]
        have hkr : (0 : ℝ) < k * r₀ * x.1 * Q := by positivity
        rw [show (k : ℝ) * r₀ * B₀ * Q * (2 * (D / (k * r₀ * x.1 * Q))) =
          2 * D * (B₀ / x.1) by field_simp]
        have : (1 : ℝ) ≤ B₀ / x.1 := by rw [le_div_iff₀ (by positivity)]; linarith
        rw [mul_assoc]
        exact one_le_mul_of_one_le_of_one_le (by linarith)
          (one_le_mul_of_one_le_of_one_le hD1 this)
      linarith
    have e2 : (x.1 : ℝ) ^ ε ≤ B₀ := by
      calc (x.1 : ℝ) ^ ε ≤ (x.1 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1' hε1
        _ = x.1 := Real.rpow_one _
        _ ≤ B₀ := hxB'
    have e3 : (((k * g * ((u.1 * v.2) * (v.1 * u.2)) : ℕ) : ℝ)) ^ ε ≤ k * g * N ^ 4 := by
      have h1 : (1 : ℝ) ≤ ((k * g * ((u.1 * v.2) * (v.1 * u.2)) : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hd0
      calc _ ≤ (((k * g * ((u.1 * v.2) * (v.1 * u.2)) : ℕ) : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 hε1
        _ = (k : ℝ) * g * (((u.1 * v.2 : ℕ) : ℝ) * ((v.1 * u.2 : ℕ) : ℝ)) := by
            rw [Real.rpow_one]; push_cast; ring
        _ ≤ k * g * (N ^ 2 * N ^ 2) := by gcongr
        _ = k * g * N ^ 4 := by ring
    calc X ^ (ε - 1) * K * (x.1 : ℝ) ^ ε * (((k * g * ((u.1 * v.2) * (v.1 * u.2)) : ℕ) : ℝ)) ^ ε
        = K * (X ^ (ε - 1) * (x.1 : ℝ) ^ ε *
          (((k * g * ((u.1 * v.2) * (v.1 * u.2)) : ℕ) : ℝ)) ^ ε) := by ring
      _ ≤ K * ((1 + k * r₀ * B₀ * Q) * B₀ * (k * g * N ^ 4)) := by gcongr
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  calc ‖indC (u.1 * v.2) (v.1 * u.2) (d * k * r₀)‖ *
        ‖x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))‖ * ‖(omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ)‖ *
        ‖(x.1.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ)‖ *
        ‖lineInf X ε x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) t‖
      ≤ 1 * 1 * 1 * (Q * k) * (K * ((1 + k * r₀ * B₀ * Q) * B₀ * (k * g * N ^ 4))) := by
        gcongr
    _ = _ := by ring

end Young.Hybrid
