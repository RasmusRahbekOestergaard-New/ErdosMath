import Mathlib
import Definitions.Def_HL_Theorem

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

theorem HollandLeinhardt.card_mul_pbarj_self_ne {u v : ι} (huv : u ≠ v) :
    ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - k) * k.choose k : ℝ) *
      pbarj μ k cls k u v = 0 := by sorry
