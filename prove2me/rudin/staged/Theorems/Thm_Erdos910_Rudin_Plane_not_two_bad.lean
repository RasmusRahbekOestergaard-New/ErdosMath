import Mathlib
import Definitions.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.not_two_bad {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X) (hXI : X ⊆ Q.I)
    (hne : X ≠ Q.I) {r : Fin 3} (h0 : pt (base planeHomeomorph) r ∈ X)
    (h2 : pt (base planeHomeomorph) (r + 2) ∈ X) : False := by sorry
