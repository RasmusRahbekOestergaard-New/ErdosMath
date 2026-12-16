import Mathlib
import Definitions.Def_EH_LFunctionStrip

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.LFunction_eq_stripSeries (Φ : ZMod q → ℂ) (h0 : ∑ i, Φ i = 0) (h1 : ∀ i, ‖Φ i‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) : ZMod.LFunction Φ s = stripSeries Φ s := by sorry
