import Mathlib
import Definitions.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn
theorem solution {x : ℝ} (hx : x ∈ Icc ((m : ℝ) + 1) ((L : ℝ) - 1)) :
    x * N - u ∈ Icc (1 : ℝ) m' := by
  have hN0 := hn.N_pos
  have hN6 : (6 : ℝ) ≤ N := by exact_mod_cast hn.six_le
  have hu := hn.hu
  have hk := hn.hk
  rw [hn.hm']
  have a := mul_le_mul_of_nonneg_right hx.1 hN0.le
  have b := mul_le_mul_of_nonneg_right hx.2 hN0.le
  constructor <;> linarith
