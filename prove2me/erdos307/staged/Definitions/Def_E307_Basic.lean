import Mathlib

namespace Erdos307

open Finset

/-- The numerator of `∑_{s∈S} 1/s` over the denominator `∏ S`. -/
def num (S : Finset ℕ) : ℕ := ∑ s ∈ S, ∏ t ∈ S.erase s, t

end Erdos307
