import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring

open Finset Pointwise

namespace B3Overlap

/-- The maximum is realized, and every shift has overlap at most k. -/
def MaxOverlap (A B : Finset ℤ) (k : ℕ) : Prop :=
  (∃ t : ℤ, #(B ∩ (A + {t})) = k) ∧ ∀ t : ℤ, #(B ∩ (A + {t})) ≤ k

end B3Overlap
