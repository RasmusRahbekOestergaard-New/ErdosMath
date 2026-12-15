import Mathlib
import Definitions.Def_EH_LargeConductor
import Theorems.Thm_ElliottHalberstam_abs_EPrimitive_sub_ELarge_le
import Theorems.Thm_ElliottHalberstam_smallConductorMass_saving

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ K > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ D Q : ℕ, (D : ℝ) ≤ Real.log x ^ B → (Q : ℝ) ≤ x →
      ∑ q ∈ Icc 1 Q, |EPrimitive x q - ELarge x D q| ≤ K * x / Real.log x ^ A := by
  obtain ⟨K, hK, hb⟩ := smallConductorMass_saving hA hB
  refine ⟨K, hK, fun x hx D Q hD hQ ↦ ?_⟩
  refine le_trans (sum_le_sum ?_) (hb x hx D Q hD hQ)
  intro q hq
  have h := (mem_Icc.mp hq).1
  have : NeZero q := ⟨by omega⟩
  exact abs_EPrimitive_sub_ELarge_le x D
