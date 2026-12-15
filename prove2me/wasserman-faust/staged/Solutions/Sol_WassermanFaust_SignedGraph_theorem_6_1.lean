import Mathlib
import Definitions.Def_WF_Balance
import Theorems.Thm_WassermanFaust_SignedGraph_isClusterable_iff

section
open SimpleGraph

namespace WassermanFaust

namespace SignedGraph

variable {V : Type*} (S : SignedGraph V)

variable {S}

theorem isClusterableFin_iff [Finite V] : S.IsClusterableFin ↔ S.IsClusterable := by
  constructor
  · rintro ⟨n, c, hc⟩
    exact ⟨Setoid.ker c, fun u v huv => by rw [hc u v huv]; rfl⟩
  · rintro ⟨r, hr⟩
    classical
    have : Fintype (Quotient r) := Fintype.ofFinite _
    let e := Fintype.equivFin (Quotient r)
    refine ⟨_, fun v => e ⟦v⟧, fun u v huv => ?_⟩
    rw [hr u v huv, Ne, e.injective.eq_iff, Quotient.eq]

end SignedGraph

namespace SignedDigraph

variable {V : Type*} (D : SignedDigraph V)

variable {D}

end SignedDigraph

end WassermanFaust
end

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}
theorem solution [Finite V] :
    S.IsClusterableFin ↔ ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → S.negCount c ≠ 1 := by
  rw [isClusterableFin_iff, isClusterable_iff]
