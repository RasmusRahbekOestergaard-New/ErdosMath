import ElliottHalberstam.EstermannCore

/-!
# Non-negative Dirichlet coefficients for Siegel's theorem

For real characters `χ₁`, `χ₂` and a character `χ₃` with `χ₃(n) = χ₁(n) χ₂(n)` for all `n`, the
Dirichlet series `ζ(s) L(s, χ₁) L(s, χ₂) L(s, χ₃)` has non-negative coefficients
(`fourCoeff_nonneg`).  The coefficient sequence is `(1 ⋆ χ₁) ⋆ (χ₂ · (1 ⋆ χ₁))`, it is
multiplicative, and at a prime power every term of the convolution is non-negative unless
`χ₂(p) = −1` and `χ₁(p) ≠ −1`; in that case one swaps the roles of `χ₁` and `χ₂`.
-/

open ArithmeticFunction hiding log
open scoped ComplexOrder
open DirichletCharacter LSeries
open scoped LSeries.notation

namespace ElliottHalberstam

variable {q1 q2 q3 : ℕ}

/-- The coefficients of `ζ(s) L(s, χ₁) L(s, χ₂) L(s, χ₃)`. -/
noncomputable def fourCoeff (χ1 : DirichletCharacter ℂ q1) (χ2 : DirichletCharacter ℂ q2)
    (χ3 : DirichletCharacter ℂ q3) : ArithmeticFunction ℂ :=
  zetaMul χ1 * (toArithmeticFunction (χ2 ·) * toArithmeticFunction (χ3 ·))

theorem isMultiplicative_fourCoeff (χ1 : DirichletCharacter ℂ q1) (χ2 : DirichletCharacter ℂ q2)
    (χ3 : DirichletCharacter ℂ q3) : (fourCoeff χ1 χ2 χ3).IsMultiplicative :=
  (isMultiplicative_zetaMul χ1).mul
    ((isMultiplicative_toArithmeticFunction χ2).mul (isMultiplicative_toArithmeticFunction χ3))

theorem fourCoeff_comm (χ1 : DirichletCharacter ℂ q1) (χ2 : DirichletCharacter ℂ q2)
    (χ3 : DirichletCharacter ℂ q3) : fourCoeff χ1 χ2 χ3 = fourCoeff χ2 χ1 χ3 := by
  rw [fourCoeff, fourCoeff, zetaMul, zetaMul]; ring

/-- `χ₂ ⋆ χ₁χ₂ = χ₂ · (1 ⋆ χ₁)`. -/
theorem twist_mul_apply {χ1 : DirichletCharacter ℂ q1} {χ2 : DirichletCharacter ℂ q2}
    {χ3 : DirichletCharacter ℂ q3} (h3 : ∀ n : ℕ, χ3 n = χ1 n * χ2 n) (n : ℕ) :
    (toArithmeticFunction (χ2 ·) * toArithmeticFunction (χ3 ·)) n = χ2 n * zetaMul χ1 n := by
  rw [zetaMul, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hmul, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : x.1 ≠ 0 := left_ne_zero_of_mul (hmul ▸ hn)
  have h2 : x.2 ≠ 0 := right_ne_zero_of_mul (hmul ▸ hn)
  simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, h1, h2, if_false, natCoe_apply,
    zeta_apply, Nat.cast_one, one_mul, h3, ← hmul, Nat.cast_mul, map_mul]
  ring

set_option backward.isDefEq.respectTransparency.types false in
theorem fourCoeff_prime_pow_nonneg {χ1 : DirichletCharacter ℂ q1}
    {χ2 : DirichletCharacter ℂ q2} {χ3 : DirichletCharacter ℂ q3} (hχ1 : χ1 ^ 2 = 1)
    (hχ2 : χ2 ^ 2 = 1) (h3 : ∀ n : ℕ, χ3 n = χ1 n * χ2 n) {p : ℕ} (hp : p.Prime)
    (hcond : χ2 p ≠ -1 ∨ χ1 p = -1) (k : ℕ) : 0 ≤ fourCoeff χ1 χ2 χ3 (p ^ k) := by
  rw [fourCoeff, ArithmeticFunction.mul_apply]
  refine Finset.sum_nonneg fun x hx ↦ ?_
  rw [twist_mul_apply h3]
  refine mul_nonneg (zetaMul_nonneg hχ1 _) ?_
  obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left _ hmul)
  rw [hj, Nat.cast_pow, map_pow]
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ2 p with h | h | h
  · rw [h]; exact mul_nonneg (pow_nonneg le_rfl j) (zetaMul_nonneg hχ1 _)
  · rw [h, one_pow, one_mul]; exact zetaMul_nonneg hχ1 _
  · have ha : χ1 p = -1 := hcond.resolve_left (not_not.mpr h)
    have hz : zetaMul χ1 (p ^ j) = if Even j then 1 else 0 := by
      simp only [zetaMul, toArithmeticFunction, coe_zeta_mul_apply, coe_mk,
        Nat.sum_divisors_prime_pow hp, pow_eq_zero_iff', hp.ne_zero, ne_eq, false_and,
        ↓reduceIte, Nat.cast_pow, map_pow, ha, neg_one_geom_sum]
      by_cases he : Even j <;> simp [he, Nat.even_add_one]
    rw [h, hz]
    split_ifs with he
    · rw [he.neg_one_pow, one_mul]; exact zero_le_one
    · rw [mul_zero]

/-- **Non-negativity of the coefficients of `ζ L(χ₁) L(χ₂) L(χ₁χ₂)`.** -/
theorem fourCoeff_nonneg {χ1 : DirichletCharacter ℂ q1} {χ2 : DirichletCharacter ℂ q2}
    {χ3 : DirichletCharacter ℂ q3} (hχ1 : χ1 ^ 2 = 1) (hχ2 : χ2 ^ 2 = 1)
    (h3 : ∀ n : ℕ, χ3 n = χ1 n * χ2 n) (n : ℕ) : 0 ≤ fourCoeff χ1 χ2 χ3 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [(isMultiplicative_fourCoeff χ1 χ2 χ3).multiplicative_factorization _ hn]
  refine Finset.prod_nonneg fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  by_cases hcond : χ2 p ≠ -1 ∨ χ1 p = -1
  · exact fourCoeff_prime_pow_nonneg hχ1 hχ2 h3 hpp hcond _
  · rw [not_or, not_not] at hcond
    rw [fourCoeff_comm]
    exact fourCoeff_prime_pow_nonneg hχ2 hχ1 (fun m ↦ by rw [h3, mul_comm]) hpp
      (Or.inl hcond.2) _

theorem LSeriesSummable_toArithmeticFunction {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable ↗(toArithmeticFunction (χ ·)) s :=
  (LSeriesSummable_congr _ fun h ↦ (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr
    (χ.LSeriesSummable_of_one_lt_re hs)

theorem LSeries_toArithmeticFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeries ↗(toArithmeticFunction (χ ·)) s = LFunction χ s := by
  rw [LFunction_eq_LSeries χ hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm

/-- `∑ (1 ⋆ χ)(n) n^{-s} = ζ(s) L(s, χ)`. -/
theorem LSeries_zetaMul {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeries ↗(zetaMul χ) s = riemannZeta s * LFunction χ s := by
  have hz : LSeriesSummable ↗((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s :=
    LSeriesSummable_zeta_iff.mpr hs
  rw [zetaMul, ArithmeticFunction.LSeries_mul' hz (LSeriesSummable_toArithmeticFunction χ hs),
    LSeries_toArithmeticFunction χ hs]
  congr 1
  exact LSeries_zeta_eq_riemannZeta hs

theorem LSeriesSummable_fourCoeff (χ1 : DirichletCharacter ℂ q1) (χ2 : DirichletCharacter ℂ q2)
    (χ3 : DirichletCharacter ℂ q3) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ↗(fourCoeff χ1 χ2 χ3) s :=
  ArithmeticFunction.LSeriesSummable_mul (LSeriesSummable_zetaMul χ1 hs)
    (ArithmeticFunction.LSeriesSummable_mul (LSeriesSummable_toArithmeticFunction χ2 hs)
      (LSeriesSummable_toArithmeticFunction χ3 hs))

theorem LSeries_fourCoeff [NeZero q1] [NeZero q2] [NeZero q3] (χ1 : DirichletCharacter ℂ q1)
    (χ2 : DirichletCharacter ℂ q2) (χ3 : DirichletCharacter ℂ q3) {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(fourCoeff χ1 χ2 χ3) s
      = riemannZeta s * (LFunction χ1 s * (LFunction χ2 s * LFunction χ3 s)) := by
  rw [fourCoeff, ArithmeticFunction.LSeries_mul' (LSeriesSummable_zetaMul χ1 hs)
    (ArithmeticFunction.LSeriesSummable_mul (LSeriesSummable_toArithmeticFunction χ2 hs)
      (LSeriesSummable_toArithmeticFunction χ3 hs)),
    ArithmeticFunction.LSeries_mul' (LSeriesSummable_toArithmeticFunction χ2 hs)
      (LSeriesSummable_toArithmeticFunction χ3 hs), LSeries_zetaMul χ1 hs,
    LSeries_toArithmeticFunction χ2 hs, LSeries_toArithmeticFunction χ3 hs]
  ring

end ElliottHalberstam
