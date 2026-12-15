import Mathlib
import Definitions.Def_E528_Basic

open Finset Filter Topology
open Erdos528
variable {k : ℕ}

theorem Erdos528.connectiveConstant_le_root (hk : 1 ≤ k) {n : ℕ} (hn : n ≠ 0) :
    connectiveConstant k ≤ (f n k : ℝ) ^ (1 / (n : ℝ)) := by sorry
