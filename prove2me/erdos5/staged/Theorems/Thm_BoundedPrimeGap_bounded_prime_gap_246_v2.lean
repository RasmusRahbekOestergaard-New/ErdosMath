import Mathlib
import Definitions.Def_BoundedPrimeGap_definitions_v2

namespace BoundedPrimeGap

theorem bounded_prime_gap_246_v2 :
    {p : ℕ | Nat.Prime p ∧
      ∃ q : ℕ, Nat.Prime q ∧ p < q ∧ q ≤ p + 246}.Infinite := by
  sorry

end BoundedPrimeGap
