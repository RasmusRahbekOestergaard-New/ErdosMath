import Mathlib
import Definitions.Def_E488_Analytic

open Finset

open scoped Classical

namespace Erdos488

/-- Erdős Problem 488, exactly as `erdos_488` in formal-conjectures. -/
def Statement : Prop := ∀ (A : Finset ℕ), A.Nonempty →
    0 ∉ A → 1 ∉ A →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    ∀ᵉ (n : ℕ) (m > n), A.max ≤ n →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        2 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n

end Erdos488
