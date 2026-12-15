import Mathlib
import Definitions.Def_HL_Theorem

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)
omit [DecidableEq V] in

theorem HollandLeinhardt.choose_sq_eq (x : ℝ) :
    ((Fintype.card V).choose k : ℝ) * x * ((Fintype.card V).choose k) =
      ∑ j ∈ range (k + 1), ((Fintype.card V).choose k *
        (Fintype.card V - k).choose (k - j) * k.choose j : ℝ) * x := by sorry
