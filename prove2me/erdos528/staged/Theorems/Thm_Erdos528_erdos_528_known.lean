import Mathlib
import Definitions.Def_E528_Basic

open Finset Filter Topology
open Erdos528
variable {k : ℕ}

theorem Erdos528.erdos_528_known (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (connectiveConstant k)) ∧
      (k : ℝ) ≤ connectiveConstant k ∧ connectiveConstant k ≤ 2 * k - 1 := by sorry
