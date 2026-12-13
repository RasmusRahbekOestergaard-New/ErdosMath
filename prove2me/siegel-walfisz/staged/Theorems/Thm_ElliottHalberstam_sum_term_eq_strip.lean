import Mathlib
import Definitions.Def_EH_LFunctionStrip

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
omit [NeZero q] in

theorem ElliottHalberstam.sum_term_eq_strip (Φ : ZMod q → ℂ) (s : ℂ) (N : ℕ) :
    ∑ n ∈ range (N + 1), LSeries.term (fun n ↦ Φ (n : ZMod q)) s n
      = periodicSum Φ N * ((N + 1 : ℕ) : ℂ) ^ (-s)
        + ∑ k ∈ range N, periodicSum Φ (k + 1) * cpowDiff (k + 1) s := by sorry
