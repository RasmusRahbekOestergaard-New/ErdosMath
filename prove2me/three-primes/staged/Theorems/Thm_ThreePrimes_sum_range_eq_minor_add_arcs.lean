import Mathlib
import Definitions.Def_TP_ThreePrimes_Arcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical
open ThreePrimes

theorem ThreePrimes.sum_range_eq_minor_add_arcs {M N L P : ℕ} (hP : 1 ≤ P) (hLP : 2 * L * P ^ 2 < N)
    (g : ℕ → ℂ) :
    ∑ j ∈ range M, g j = ∑ j ∈ minor M N L P, g j + ∑ x ∈ arcIdx P, ∑ j ∈ arc M N L x, g j := by sorry
