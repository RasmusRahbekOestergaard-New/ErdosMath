import Mathlib.Combinatorics.Additive.CauchyDavenport

namespace Vosper

/-- The first n terms starting at a with common difference d. -/
def progression {p : ℕ} (a d : ZMod p) (n : ℕ) : Finset (ZMod p) :=
  (Finset.range n).image fun i => a + i • d

end Vosper
