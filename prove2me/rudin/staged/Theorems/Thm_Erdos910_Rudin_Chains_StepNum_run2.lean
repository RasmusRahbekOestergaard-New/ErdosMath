import Mathlib
import Definitions.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

theorem Erdos910.Rudin.Chains.StepNum.run2 {x : ℝ} (hx : Good L m x) :
    u + 2 * k + 1 - x * N ∈ Icc ((m' : ℝ) + 1) ((L' : ℝ) - 1) := by sorry
