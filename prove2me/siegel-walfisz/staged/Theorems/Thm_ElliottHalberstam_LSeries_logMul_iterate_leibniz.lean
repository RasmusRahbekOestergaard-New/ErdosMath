import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds

open Finset LSeries Filter Topology
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam

theorem ElliottHalberstam.LSeries_logMul_iterate_leibniz {f g : ℕ → ℂ} (hf : abscissaOfAbsConv f ≤ 1)
    (hg : abscissaOfAbsConv g ≤ 1)
    (h0 : ∀ s : ℂ, 1 < s.re → LSeries (logMul g) s = LSeries f s * LSeries g s) :
    ∀ (m : ℕ) (s : ℂ), 1 < s.re → LSeries (logMul^[m + 1] g) s
      = ∑ ij ∈ antidiagonal m, (m.choose ij.1 : ℂ)
          * (LSeries (logMul^[ij.1] f) s * LSeries (logMul^[ij.2] g) s) := by sorry
