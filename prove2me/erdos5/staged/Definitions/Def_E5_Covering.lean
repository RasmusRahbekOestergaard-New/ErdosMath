import Mathlib

open Finset

namespace Erdos5

end Erdos5

namespace Erdos5

open Classical in
/-- The integers of `[1, U]` with no prime factor in `(z, y]`. -/
noncomputable def unsifted (U z y : ℕ) : Finset ℕ :=
  (Icc 1 U).filter fun m => ∀ p, p.Prime → z < p → p ≤ y → ¬ p ∣ m

end Erdos5
