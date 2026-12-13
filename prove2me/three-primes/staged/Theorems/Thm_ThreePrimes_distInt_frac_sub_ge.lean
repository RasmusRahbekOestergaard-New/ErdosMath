import Mathlib
import Definitions.Def_TP_ThreePrimes_Arcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical
open ThreePrimes

theorem ThreePrimes.distInt_frac_sub_ge {P : ℕ} {x y : Σ _ : ℕ, ℕ} (hx : x ∈ arcIdx P) (hy : y ∈ arcIdx P)
    (hxy : x ≠ y) : 1 / (P : ℝ) ^ 2 ≤ distInt ((x.2 : ℝ) / x.1 - (y.2 : ℝ) / y.1) := by sorry
