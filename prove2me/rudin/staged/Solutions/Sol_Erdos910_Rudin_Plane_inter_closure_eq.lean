import Mathlib
import Definitions.Def_Rudin_Continuum_Product
import Theorems.Thm_Erdos910_Rudin_Plane_closure_diff_carrier

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution {S : Set E} {U : Section Q} (hU : U ∈ Q.G S) :
    S ∩ closure U.carrier = S ∩ U.carrier := by
  apply Subset.antisymm
  · rintro x ⟨hxS, hx⟩
    by_contra hxU
    have : x ∈ U.ends := by
      rw [← closure_diff_carrier]
      exact ⟨hx, fun h => hxU ⟨hxS, h⟩⟩
    exact hU.1.le_bot ⟨hxS, this⟩
  · exact inter_subset_inter_right _ subset_closure
