/-
Passing from a Dirichlet character to the primitive character inducing it.
-/
import ElliottHalberstam.CharacterExpansion

/-!
# Passing to primitive characters

A character `χ` mod `q` and the primitive character `χ*` inducing it agree on integers coprime
to `q`, so `ψ(x, χ)` and `ψ(x, χ*)` differ only in the prime powers `n ≤ x` sharing a factor
with `q`:

`|ψ(x, χ) − ψ(x, χ*)| ≤ ∑_{n ≤ x, (n, q) > 1} Λ(n)` (`norm_psiChar_sub_primitive_le`).
-/

open Finset ArithmeticFunction

namespace ElliottHalberstam

/-- `|ψ(x, χ) − ψ(x, χ*)| ≤ ∑_{n ≤ x, (n, q) > 1} Λ(n)`, where `χ*` is the primitive character
inducing `χ`. -/
theorem norm_psiChar_sub_primitive_le {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ‖psiChar x χ - psiChar x χ.primitiveCharacter‖ ≤
      ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n := by
  rw [psiChar, psiChar, ← sum_sub_distrib, sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
  by_cases hn : Nat.Coprime n q
  · have h : χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod q) := by
      have := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ))
        (Nat.isCoprime_iff_coprime.2 hn)
      simpa using this
    simp [hn, h]
  · have h0 : χ (n : ZMod q) = 0 := by
      have := (χ.apply_eq_zero_iff (n : ℤ)).2 (fun h ↦ hn (Nat.isCoprime_iff_coprime.1 h))
      simpa using this
    rw [if_pos hn, h0, mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (DirichletCharacter.norm_le_one _ _)

end ElliottHalberstam
