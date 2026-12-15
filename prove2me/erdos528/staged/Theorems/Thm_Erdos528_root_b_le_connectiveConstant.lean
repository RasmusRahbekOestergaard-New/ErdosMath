import Mathlib
import Definitions.Def_E528_Basic

open Finset Filter Topology
open Erdos528
variable {k : ℕ}

theorem Erdos528.root_b_le_connectiveConstant (hk : 1 ≤ k) (i : Fin k) {n : ℕ} (hn : n ≠ 0) :
    (b i n : ℝ) ^ (1 / (n : ℝ)) ≤ connectiveConstant k := by sorry
