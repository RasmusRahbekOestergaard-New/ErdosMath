import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring

namespace B3Rigidity

/-- In an equality of triple sums, the first summand must occur on the other side.
Quantification over all orders and cancellation give uniqueness up to permutation. -/
def IsB3 (A : Finset ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A,
    x + y + z = u + v + w → x = u ∨ x = v ∨ x = w

end B3Rigidity
