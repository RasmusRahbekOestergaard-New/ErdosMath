/-
Character sums over primes in terms of the error terms in residue classes.
-/
import ElliottHalberstam.CharacterExpansion

/-!
# `ψ(x, χ)` in terms of residue classes

For a non-principal character `χ` mod `q`,
`ψ(x, χ) = ∑_{a ∈ (ℤ/q)ˣ} χ(a) (ψ(x; q, a) − ψ(x)/φ(q))` (`psiChar_eq_sum_units`), so
`|ψ(x, χ)| ≤ φ(q) E_ψ(x; q)` (`norm_psiChar_le`).  This is how the Siegel–Walfisz theorem is
used for the characters of small conductor in Bombieri–Vinogradov.
-/

open Finset ArithmeticFunction

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

/-- `ψ(x, χ) = ∑_{a ∈ (ℤ/q)ˣ} χ(a) ψ(x; q, a)`. -/
theorem psiChar_eq_sum_psiMod (χ : DirichletCharacter ℂ q) (x : ℝ) :
    psiChar x χ = ∑ a : (ZMod q)ˣ, χ a * (psiMod x q a : ℂ) := by
  have h1 : psiChar x χ = ∑ a : ZMod q, χ a * (psiMod x q a : ℂ) := by
    rw [psiChar, ← sum_fiberwise (Ioc (0 : ℕ) ⌊x⌋₊) (fun n : ℕ ↦ (n : ZMod q))]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [psiMod, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [(mem_filter.1 hn).2, mul_comm]
  rw [h1]
  refine (Fintype.sum_of_injective (fun a : (ZMod q)ˣ ↦ (a : ZMod q)) Units.val_injective _ _
    (fun a ha ↦ ?_) fun _ ↦ rfl).symm
  have hnu : ¬ IsUnit a := fun hu ↦ ha ⟨hu.unit, rfl⟩
  rw [MulChar.map_nonunit χ hnu, zero_mul]

/-- For non-principal `χ`, `ψ(x, χ) = ∑_a χ(a) (ψ(x; q, a) − ψ(x)/φ(q))`. -/
theorem psiChar_eq_sum_units {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (x : ℝ) :
    psiChar x χ = ∑ a : (ZMod q)ˣ,
      χ a * ((psiMod x q a - Chebyshev.psi x / (q.totient : ℝ) : ℝ) : ℂ) := by
  have h0 : ∑ a : (ZMod q)ˣ, χ (a : ZMod q) = 0 := by
    have h := MulChar.sum_eq_zero_of_ne_one hχ
    rw [← h]
    refine Fintype.sum_of_injective (fun a : (ZMod q)ˣ ↦ (a : ZMod q)) Units.val_injective _ _
      (fun a ha ↦ ?_) fun _ ↦ rfl
    exact MulChar.map_nonunit χ fun hu ↦ ha ⟨hu.unit, rfl⟩
  rw [psiChar_eq_sum_psiMod]
  have : ∀ a : (ZMod q)ˣ, χ a * ((psiMod x q a - Chebyshev.psi x / (q.totient : ℝ) : ℝ) : ℂ) =
      χ a * (psiMod x q a : ℂ) - χ a * ((Chebyshev.psi x / (q.totient : ℝ) : ℝ) : ℂ) := fun a ↦ by
    push_cast; ring
  simp_rw [this]
  rw [sum_sub_distrib, ← sum_mul, h0, zero_mul, sub_zero]

/-- `|ψ(x, χ)| ≤ φ(q) E_ψ(x; q)` for a non-principal character `χ` mod `q`. -/
theorem norm_psiChar_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (x : ℝ) :
    ‖psiChar x χ‖ ≤ q.totient * EPsi x q := by
  rw [psiChar_eq_sum_units hχ]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a : (ZMod q)ˣ, ‖χ a * ((psiMod x q a - Chebyshev.psi x / (q.totient : ℝ) : ℝ) : ℂ)‖
      ≤ ∑ _a : (ZMod q)ˣ, EPsi x q := by
        refine sum_le_sum fun a _ ↦ ?_
        rw [norm_mul, χ.unit_norm_eq_one a, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact le_ciSup (f := fun a : (ZMod q)ˣ ↦
          |psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)|) (Set.finite_range _).bddAbove a
    _ = q.totient * EPsi x q := by
        rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]

end ElliottHalberstam
