import Mathlib
import Definitions.Def_EH_Conductor

open Finset
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_ne_one_le_sum_divisors {q : ℕ} [NeZero q] (G : CharPair → ℝ) (hG : ∀ s, 0 ≤ G s) :
    ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), G (primitivePair χ) ≤
      ∑ d ∈ q.divisors with 2 ≤ d,
        ∑ χ' : DirichletCharacter ℂ d with χ'.IsPrimitive, G ⟨d, χ'⟩ := by sorry
