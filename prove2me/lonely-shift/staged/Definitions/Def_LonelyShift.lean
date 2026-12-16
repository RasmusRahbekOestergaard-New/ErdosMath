import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace LonelyShift

/-- A common positive time at distance at least 1/k from every integer. -/
def Lonely (k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ v ∈ S, ∀ z : ℤ, 1 / (k : ℝ) ≤ |(v : ℝ)*t - z|

/-- The two opposite nonzero residues are counted as a single class. -/
def cls (q v : ℕ) := min (v%q) (q-v%q)

/-- The nearby-grid search is incomplete even with all pivots. -/
def exampleSpeeds : Finset ℕ :=
  {10,48,51,58,59,92,98,171,178,195,198,199,219,224,304}

end LonelyShift
