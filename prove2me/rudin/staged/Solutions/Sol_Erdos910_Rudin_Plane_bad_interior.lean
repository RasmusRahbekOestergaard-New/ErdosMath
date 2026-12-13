import Mathlib
import Definitions.Def_Rudin_Construction
import Definitions.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
open Fin.CommRing
theorem solution (k : ℕ) (r : Fin 3) :
    pt (base planeHomeomorph) r ∈ interior ((Q.Γ k).link 0) ∨
    pt (base planeHomeomorph) r ∈ interior ((Q.Γ k).link (stage k).m) ∨
    pt (base planeHomeomorph) r ∈ interior ((Q.Γ k).link ((stage k).L - 1)) := by
  have h := pt_mem (base planeHomeomorph) r k
  generalize r - (k : Fin 3) = r' at h
  fin_cases r'
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
