import Mathlib
import Definitions.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
theorem solution : Fintype.card (IsoClass 2) = 3 := by decide
