import Mathlib

open Finset Filter Topology

open scoped Classical

namespace Erdos488

/-- The 61-smooth numbers. -/
abbrev S : Set ℕ := Nat.smoothNumbers 62

/-- `Psi x` is the number of 61-smooth integers in `[1, x]`. -/
noncomputable def Psi (x : ℕ) : ℕ := #{u ∈ Icc 1 x | u ∈ S}

end Erdos488
