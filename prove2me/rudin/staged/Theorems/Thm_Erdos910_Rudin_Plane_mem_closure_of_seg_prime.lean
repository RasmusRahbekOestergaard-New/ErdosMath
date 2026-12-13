import Mathlib
import Definitions.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q}

theorem Erdos910.Rudin.Plane.mem_closure_of_seg_prime {X : Set E} {x₀ s y : ℝ} (hs : s < x₀)
    (hx : Icc s x₀ ⊆ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1)
    (h : ∀ x ∈ Ioo s x₀, (stage U.k).φ (x, y) ∈ X) : (stage U.k).φ (x₀, y) ∈ closure X := by sorry
