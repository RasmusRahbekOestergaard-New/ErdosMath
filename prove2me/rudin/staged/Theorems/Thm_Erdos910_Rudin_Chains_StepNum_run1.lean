import Mathlib
import Definitions.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

theorem Erdos910.Rudin.Chains.StepNum.run1 {x : ℝ} (hx : x ∈ Icc ((m : ℝ) + 1) ((L : ℝ) - 1)) :
    x * N - u ∈ Icc (1 : ℝ) m' := by sorry
