import Mathlib

open Finset
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.sum_conj_char_mul_char (j' j : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ j') * χ j =
      if IsUnit j' ∧ j' = j then (q.totient : ℂ) else 0 := by sorry
