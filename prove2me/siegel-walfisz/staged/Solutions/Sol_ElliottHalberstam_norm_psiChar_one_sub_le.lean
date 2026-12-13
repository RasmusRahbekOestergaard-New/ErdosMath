import Mathlib
import Definitions.Def_EH_CharacterExpansion

open Finset ArithmeticFunction
open ElliottHalberstam
open ElliottHalberstam in
theorem solution (q : ℕ) (x : ℝ) :
    ‖psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)‖ ≤
      ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n := by
  rw [psiChar, Chebyshev.psi, Complex.ofReal_sum, ← sum_sub_distrib, sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
  by_cases hn : Nat.Coprime n q
  · have h1 : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).2 hn)
    simp [hn, h1]
  · have h0 : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 0 :=
      MulChar.map_nonunit _ fun hu ↦ hn ((ZMod.isUnit_iff_coprime n q).1 hu)
    rw [if_pos hn, h0, mul_zero, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg vonMangoldt_nonneg]
