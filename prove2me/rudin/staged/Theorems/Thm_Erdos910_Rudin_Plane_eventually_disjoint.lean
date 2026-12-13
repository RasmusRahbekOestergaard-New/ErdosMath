import Mathlib
import Definitions.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.eventually_disjoint {F : Set E} (hF : IsClosed F) {z : E} (hz : z ∉ F) :
    ∃ n₀ : ℕ, ∀ t, n₀ ≤ t → ∀ i < (stage t).L, z ∈ (stage t).φ '' slink i →
      Disjoint ((stage t).φ '' slink i) F := by sorry
