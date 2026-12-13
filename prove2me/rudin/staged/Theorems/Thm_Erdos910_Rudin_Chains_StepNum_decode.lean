import Mathlib
import Definitions.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

theorem Erdos910.Rudin.Chains.StepNum.decode {x y : ℝ} (hx : Good L m x) {p : ℝ × ℝ} (hp : p ∈ rect L')
    (hMp : stepMap N u k p = (x, y)) :
    ((m : ℝ) + 1 ≤ x ∧ p = (x * N - u, N * y - 1) ∧ y ≤ 2 / N) ∨
    (p = (u + 2 * k + 1 - x * N, 5 - N * y) ∧ 4 / N ≤ y) := by sorry
