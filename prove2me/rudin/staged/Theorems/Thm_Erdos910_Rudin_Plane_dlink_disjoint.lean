import Mathlib
import Definitions.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.dlink_disjoint {F : Set E} (hF : IsClosed F) {r : Fin 3}
    (hr : pt (base planeHomeomorph) r ∉ F) :
    ∃ n₀ : ℕ, ∀ t, n₀ ≤ t → Disjoint ((stage t).dlink (r - t)) F := by sorry
