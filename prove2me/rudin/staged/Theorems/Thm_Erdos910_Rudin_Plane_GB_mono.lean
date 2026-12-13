import Mathlib
import Definitions.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q}

theorem Erdos910.Rudin.Plane.GB.mono {S : Set E} {β : Box} (hSc : IsClosed S) (hβ : β.Ok U) (hG : GB U S β)
    {C' : Set ℝ} (hC' : RelOpen U C') (hCC : C' ⊆ β.C) : GB U S ⟨β.a, β.b, C'⟩ := by sorry
