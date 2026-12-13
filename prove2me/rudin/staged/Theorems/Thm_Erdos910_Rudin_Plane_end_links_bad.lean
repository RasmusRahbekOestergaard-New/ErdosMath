import Mathlib
import Definitions.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.end_links_bad (k : ℕ) : (∃ z ∈ Q.bad, z ∈ (Q.Γ k).link 0) ∧
    (∃ z ∈ Q.bad, z ∈ (Q.Γ k).link ((Q.Γ k).len - 1)) := by sorry
