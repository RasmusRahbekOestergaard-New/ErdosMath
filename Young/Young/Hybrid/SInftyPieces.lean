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

end Young.Hybrid
