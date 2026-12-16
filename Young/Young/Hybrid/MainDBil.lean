/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.MainDiag
import Young.Hybrid.SInftyNear

/-!
# The error sum `𝒟` as separated bilinear forms (blueprint, Section 5.5)

For fixed `g`, the bilinear form `Σ_{u,v} A_u \bar A_v R_𝒟(g; u₁v₂, v₁u₂)` is expanded into
pieces indexed by `(d, r₀, S, χ)`: Möbius over `d ∣ g`, the `(kg)`-smooth `r₀`, the separation
subsets `S` of `δ_{kg u₁u₂v₁v₂}(1)`, and the primitive characters `χ`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid

open scoped Classical in
/-- The conductor weight of the `𝒟` pieces: `κ(c) = 1[(c, kg) = 1] ν_c(1) h_𝒟(d, r₀, c) / φ(c)`. -/
noncomputable def kapD (Y : ℝ) (k g d r c : ℕ) : ℂ :=
  if Nat.Coprime c (k * g) then (c.totient : ℂ)⁻¹ * nuFac c 1 * hDw Y g d r c else 0

open scoped Classical in
/-- The `(u, v)`-form of a piece. -/
noncomputable def formD (w : YWeight) (T N : ℝ) (ℓ : ℕ) (A A' : ℕ × ℕ → ℂ)
    (x : Σ j : ℕ, DirichletCharacter ℂ j) : ℂ :=
  ∑ u ∈ pairs N, ∑ v ∈ pairs N,
    if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHat w T (logRatio u v) else 0

open scoped Classical in
/-- **One `(u, v)` term of the `𝒟` form, separated.** -/
theorem RD_term_sep (w : YWeight) {T Y N : ℝ} {k B g : ℕ} (hk : k ≠ 0) (hg : g ≠ 0)
    (A : ℕ × ℕ → ℂ) {u v : ℕ × ℕ} (hu : u ∈ pairs N) (hv : v ∈ pairs N) :
    A u * conj (A v) * RD w T Y k B g (u.1 * v.2) (v.1 * u.2) =
      ∑ d ∈ g.divisors, ∑ r ∈ Icc 1 B, ∑ S ∈ (primeBox (k * g) N).powerset, ∑ x ∈ allPrim B,
        (μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) * (∏ p ∈ S, sepF 1 p) *
          kapD Y k g d r x.1 *
          (if orthCond (d * k * r) u v then
            twist (sepCoeff A (k * g) S 1) x u * conj (twist (sepCoeff' A (k * g) S 1) x v) *
              wHat w T (logRatio u v) else 0) := by
  have hkg : k * g ≠ 0 := mul_ne_zero hk hg
  -- one `(d, r, x)` term
  have key : ∀ d r : ℕ, ∀ x : Σ j : ℕ, DirichletCharacter ℂ j,
      A u * conj (A v) * wHat w T (logRatio u v) * ((μ d : ℂ) *
        (if (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧
            Nat.Coprime x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) then
          indC (u.1 * v.2) (v.1 * u.2) (d * k * r) * (x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))) *
            kap0 x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) * hDw Y g d r x.1
        else 0)) =
      ∑ S ∈ (primeBox (k * g) N).powerset,
        (μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) * (∏ p ∈ S, sepF 1 p) *
          kapD Y k g d r x.1 *
          (if orthCond (d * k * r) u v then
            twist (sepCoeff A (k * g) S 1) x u * conj (twist (sepCoeff' A (k * g) S 1) x v) *
              wHat w T (logRatio u v) else 0) := by
    intro d r x
    have hK : k * g * ((u.1 * v.2) * (v.1 * u.2)) = k * g * (u.1 * u.2 * v.1 * v.2) := by ring
    have hsep := charPart_delta_eq A hkg hu hv x (s := 1) (by norm_num)
    by_cases hsm : ∀ p, p.Prime → p ∣ r → p ∣ k * g
    swap
    · rw [if_neg (fun h ↦ hsm h.1), mul_zero, mul_zero]
      symm
      refine sum_eq_zero fun S _ ↦ ?_
      rw [if_neg hsm]; ring
    rw [hK]
    have hchar : x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ)) * (A u * conj (A v)) =
        charPart A x u v := by
      unfold charPart
      push_cast
      simp only [map_mul, Complex.conj_conj]
      ring
    by_cases hc : Nat.Coprime x.1 (k * g * (u.1 * u.2 * v.1 * v.2))
    · have hkc : Nat.Coprime x.1 (k * g) := Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hc
      rw [if_pos (And.intro hsm hc)]
      rw [if_pos hc, if_pos hkc] at hsep
      unfold kapD kap0
      simp only [if_pos hkc, if_pos hsm]
      rw [indC_eq_orth]
      have e : A u * conj (A v) * wHat w T (logRatio u v) * ((μ d : ℂ) *
          ((if orthCond (d * k * r) u v then (1 : ℂ) else 0) *
            (x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))) *
            ((x.1.totient : ℂ)⁻¹ * (nuFac x.1 1 * deltaFac x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) 1)) *
            hDw Y g d r x.1)) =
          (μ d : ℂ) * (if orthCond (d * k * r) u v then (1 : ℂ) else 0) * wHat w T (logRatio u v) *
            ((x.1.totient : ℂ)⁻¹ * nuFac x.1 1 * hDw Y g d r x.1) *
            (charPart A x u v * deltaFac x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) 1) := by
        rw [← hchar]; ring
      rw [e, hsep, mul_sum]
      refine sum_congr rfl fun S _ ↦ ?_
      split_ifs <;> ring
    · have hz : ∀ S, twist (sepCoeff A (k * g) S 1) x u *
          conj (twist (sepCoeff' A (k * g) S 1) x v) = 0 ∨ ¬ Nat.Coprime x.1 (k * g) := by
        intro S
        by_cases hkc : Nat.Coprime x.1 (k * g)
        · left
          refine twist_mul_eq_zero _ _ x fun h ↦ hc ?_
          have : k * g * (u.1 * u.2 * v.1 * v.2) = (k * g) * (u.1 * u.2 * v.1 * v.2) := rfl
          exact Nat.Coprime.mul_right hkc h
        · right; exact hkc
      rw [if_neg (fun h ↦ hc h.2), mul_zero, mul_zero]
      symm
      refine sum_eq_zero fun S _ ↦ ?_
      unfold kapD
      rcases hz S with h | h
      · split_ifs <;> simp [h]
      · rw [if_neg h]; ring
  unfold RD wGen
  rw [show Real.log ((u.1 * v.2 : ℕ) : ℝ) - Real.log ((v.1 * u.2 : ℕ) : ℝ) = logRatio u v from rfl]
  conv_lhs => simp only [Finset.mul_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm (s := (primeBox (k * g) N).powerset)]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← key d r x]
  ring

end Young.Hybrid
