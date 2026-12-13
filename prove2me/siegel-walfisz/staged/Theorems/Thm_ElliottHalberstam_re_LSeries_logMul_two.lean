import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds

open Finset LSeries Filter Topology Nat
open ElliottHalberstam

theorem ElliottHalberstam.re_LSeries_logMul_two {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (habs : abscissaOfAbsConv (fun n ↦ (a n : ℂ)) ≤ 1) (n : ℕ) :
    0 ≤ (LSeries (logMul^[n] (fun n ↦ (a n : ℂ))) 2).re ∧
      (n = 0 → a 1 ≤ (LSeries (logMul^[n] (fun n ↦ (a n : ℂ))) 2).re) := by sorry
