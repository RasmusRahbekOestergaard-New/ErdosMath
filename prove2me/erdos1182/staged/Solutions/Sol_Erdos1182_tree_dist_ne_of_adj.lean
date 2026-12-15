import Mathlib
import Definitions.Def_E1182_Basic

open Finset
open Erdos1182
variable {V : Type*} {T : SimpleGraph V}
theorem solution (hT : T.IsTree) (r : V) {u v : V} (huv : T.Adj u v) :
    T.dist r u ≠ T.dist r v := by
  classical
  intro hd
  obtain ⟨pu, hpu, hlu⟩ := hT.connected.exists_path_of_dist r u
  obtain ⟨pv, hpv, hlv⟩ := hT.connected.exists_path_of_dist r v
  by_cases hu : u ∈ pv.support
  · have h1 := SimpleGraph.Walk.length_takeUntil_lt_length hu huv.ne
    have h2 := SimpleGraph.dist_le (pv.takeUntil u hu)
    lia
  · have hv := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hpu hpv huv hu
    have h1 := SimpleGraph.Walk.length_takeUntil_lt_length hv huv.ne'
    have h2 := SimpleGraph.dist_le (pu.takeUntil v hv)
    lia
