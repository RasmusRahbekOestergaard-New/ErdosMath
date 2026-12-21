import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs
import Definitions.Def_E5_TwinSieve

open Finset Filter Real
open scoped Topology

namespace Erdos5

/-- The indices `n` of the gaps between consecutive primes below `x`. -/
noncomputable def gapIndices (x : ℕ) : Finset ℕ := range (Nat.count Nat.Prime x - 1)

open Classical in
/-- The good indices: `n ≥ x / log² x` and `ε log x < p (n+1) - p n ≤ 32 log x`,
with `ε = 1/393216`. -/
noncomputable def goodIndices (x : ℕ) : Finset ℕ :=
  {n ∈ gapIndices x | (x : ℝ) / log x ^ 2 ≤ n ∧ 1 / 393216 * log (x : ℝ) < primeGap n ∧
    (primeGap n : ℝ) ≤ 32 * log x}

end Erdos5
