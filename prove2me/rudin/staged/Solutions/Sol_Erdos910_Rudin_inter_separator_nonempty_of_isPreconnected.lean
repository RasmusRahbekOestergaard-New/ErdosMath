import Mathlib
import Definitions.Def_Rudin_Separators

open Set Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [TopologicalSpace E]
theorem solution {K N F : Set E} (hN : IsPreconnected N)
    (hNK : N ⊆ K) (hdense : K ⊆ closure N) (hF : IsSeparator K F) : (N ∩ F).Nonempty := by
  obtain ⟨-, -, U, V, hU, hV, hUV, hcov, ⟨y, ⟨hyK, -⟩, hyU⟩, ⟨z, ⟨hzK, -⟩, hzV⟩⟩ := hF
  by_contra hNF
  rw [not_nonempty_iff_eq_empty] at hNF
  have hsub : N ⊆ U ∪ V := fun x hx =>
    hcov ⟨hNK hx, fun hxF => (eq_empty_iff_forall_notMem.1 hNF) x ⟨hx, hxF⟩⟩
  have hNU : (N ∩ U).Nonempty := (mem_closure_iff.1 (hdense hyK) U hU hyU).mono fun _ h => ⟨h.2, h.1⟩
  have hNV : (N ∩ V).Nonempty := (mem_closure_iff.1 (hdense hzK) V hV hzV).mono fun _ h => ⟨h.2, h.1⟩
  obtain ⟨x, -, hxU, hxV⟩ := hN U V hU hV hsub hNU hNV
  exact hUV.le_bot ⟨hxU, hxV⟩
