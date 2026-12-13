import Mathlib
import Definitions.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.pullback_decode {X : Set E} (hXI : X ⊆ Q.I) {t : ℕ} {p : ℝ × ℝ} (hp : p ∈ pre X t)
    (hx : Good (stage t).L (stage t).m p.1) :
    ∃ p' ∈ pre X (t + 1),
      (((stage t).m : ℝ) + 1 ≤ p.1 ∧ p'.1 ∈ Icc (1 : ℝ) (stage (t + 1)).m ∧
        p'.2 = (numN (base planeHomeomorph) (t + 1) : ℝ) * p.2 - 1) ∨
      (p'.1 ∈ Icc (((stage (t + 1)).m : ℝ) + 1) ((stage (t + 1)).L - 1) ∧
        p'.2 = 5 - (numN (base planeHomeomorph) (t + 1) : ℝ) * p.2) := by sorry
