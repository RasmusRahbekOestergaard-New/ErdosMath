import Mathlib
import Definitions.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_multiples_eq {d : ℕ} (hd : 0 < d) (Q : ℕ) (g : ℕ → ℝ) :
    ∑ q ∈ Icc 1 Q with d ∣ q, g q = ∑ k ∈ Icc 1 (Q / d), g (d * k) := by sorry
