import Mathlib
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs

open Finset Filter Real
open scoped Topology
open Erdos5

theorem Erdos5.exists_primeGap_gt (N U : ℕ) (hN : 2 ≤ N) (h : ∀ m ∈ Icc 1 U, ¬ (N + m).Prime) :
    ∃ n, n + 1 = Nat.primeCounting N ∧ n ≤ N ∧ U < primeGap n := by sorry
