import Mathlib

open Finset SimpleGraph

namespace WassermanFaust

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- The numerator of Freeman's index: `∑ᵢ [d(n*) - d(nᵢ)]`. -/
def degreeSpread (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v, (G.maxDegree - G.degree v)

/-- Freeman's group degree centralization index `C_D`. -/
noncomputable def degreeCentralization (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  degreeSpread G / ((Fintype.card V - 1 : ℕ) * (Fintype.card V - 2 : ℕ) : ℝ)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

end WassermanFaust
