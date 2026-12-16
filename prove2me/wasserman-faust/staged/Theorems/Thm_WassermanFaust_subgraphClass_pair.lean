import Mathlib
import Definitions.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}

theorem WassermanFaust.subgraphClass_pair {Ω : Type*} (X : Ω → Fin g → Fin g → Bool) (ω : Ω) {a b : Fin g}
    (hab : a ≠ b) : subgraphClass 2 X ω {a, b} = dyadOf (X ω a b) (X ω b a) := by sorry
