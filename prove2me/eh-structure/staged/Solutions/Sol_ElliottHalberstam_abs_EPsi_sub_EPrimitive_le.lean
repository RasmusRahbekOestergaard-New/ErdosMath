import Mathlib
import Definitions.Def_EH_PrimitiveCancellation
import Theorems.Thm_ElliottHalberstam_primitiveWave_error

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam
theorem solution (x : ℝ) {q : ℕ} [NeZero q] :
    |EPsi x q - EPrimitive x q| ≤
      (q.primeFactors.card : ℝ) * Real.log (⌊x⌋₊ : ℝ) := by
  let F := fun a : (ZMod q)ˣ ↦ |psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)|
  let G := fun a : (ZMod q)ˣ ↦ ‖primitiveWave x a‖ / (q.totient : ℝ)
  have he : EPrimitive x q = ⨆ a, G a := by
    rw [EPrimitive, dif_neg (NeZero.ne q)]
  have hf : EPsi x q = ⨆ a, F a := rfl
  have hb (a : (ZMod q)ˣ) : |F a - G a| ≤
      (q.primeFactors.card : ℝ) * Real.log (⌊x⌋₊ : ℝ) := primitiveWave_error x a
  rw [hf, he, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun a ↦ ?_
    linarith [(abs_sub_le_iff.mp (hb a)).1, le_ciSup (Set.finite_range G).bddAbove a]
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun a ↦ ?_
    linarith [(abs_sub_le_iff.mp (hb a)).2, le_ciSup (Set.finite_range F).bddAbove a]
