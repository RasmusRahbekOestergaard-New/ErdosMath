import Mathlib
import Definitions.Def_WF_Balance
import Theorems.Thm_WassermanFaust_SignedGraph_isBalanced_iff_exists_bipartition

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}
theorem solution (hS : S.IsBalanced) : S.IsClusterable := by
  obtain ⟨A, hA⟩ := isBalanced_iff_exists_bipartition.mp hS
  refine ⟨⟨fun u v => (u ∈ A ↔ v ∈ A), ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩⟩,
    fun u v huv => ?_⟩
  rw [hA u v huv]
  show (u ∈ A ↔ v ∉ A) ↔ ¬ (u ∈ A ↔ v ∈ A)
  tauto
