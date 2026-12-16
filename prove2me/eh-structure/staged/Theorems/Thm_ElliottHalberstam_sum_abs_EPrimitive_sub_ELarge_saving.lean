import Mathlib
import Definitions.Def_EH_LargeConductor

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.sum_abs_EPrimitive_sub_ELarge_saving {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ K > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ D Q : ℕ, (D : ℝ) ≤ Real.log x ^ B → (Q : ℝ) ≤ x →
      ∑ q ∈ Icc 1 Q, |EPrimitive x q - ELarge x D q| ≤ K * x / Real.log x ^ A := by sorry
