import Mathlib
import Definitions.Def_Rudin_Construction
import Definitions.Def_Rudin_Continuum_Subcontinua
import Theorems.Thm_Erdos910_Rudin_Plane_eventually_disjoint

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

section generic

variable {Z : Type*} [TopologicalSpace Z]

end generic

namespace Plane

open Chains
open RudinSeq (Section)

theorem pt_mem_dlink (r : Fin 3) (t : ℕ) :
    pt (base planeHomeomorph) r ∈ (stage t).dlink (r - t) :=
  interior_subset (pt_mem _ r t)

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution {F : Set E} (hF : IsClosed F) {r : Fin 3}
    (hr : pt (base planeHomeomorph) r ∉ F) :
    ∃ n₀ : ℕ, ∀ t, n₀ ≤ t → Disjoint ((stage t).dlink (r - t)) F := by
  obtain ⟨n₀, h⟩ := eventually_disjoint hF hr
  refine ⟨n₀, fun t ht => ?_⟩
  obtain ⟨i, hi, he⟩ := (stage t).dlink_eq_link (r - t)
  have hm := pt_mem_dlink r t
  rw [he] at hm ⊢
  exact h t ht i hi hm
