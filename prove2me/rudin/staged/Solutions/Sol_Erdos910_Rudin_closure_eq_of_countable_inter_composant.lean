import Mathlib
import Definitions.Def_Rudin_Continua

section
open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type*} [MetricSpace E]

variable {K : Set E} {p q : E}

theorem subset_composant {C : Set E} (hC : IsContinuum C) (hpC : p ∈ C) (hCK : C ⊆ K)
    (hne : C ≠ K) : C ⊆ composant K p :=
  fun _ hx => ⟨C, ⟨hC, hpC, hCK, hne⟩, hx⟩

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [MetricSpace E]
variable {K : Set E} {p q : E}
theorem solution (hK : IsContinuum K) {M N : Set E}
    (hMK : M ⊆ K) (hcount : ∀ p, (M ∩ composant K p).Countable) (hNM : N ⊆ M)
    (hN : IsPreconnected N) (hNt : N.Nontrivial) : closure N = K := by
  have hsub : closure N ⊆ K := closure_minimal (hNM.trans hMK) hK.1.isClosed
  by_contra hne
  obtain ⟨x, hx⟩ := hNt.nonempty
  have hcont : IsContinuum (closure N) :=
    ⟨hK.1.of_isClosed_subset isClosed_closure hsub, ⟨⟨x, subset_closure hx⟩, hN.closure⟩⟩
  have hNc : N ⊆ M ∩ composant K x := fun y hy =>
    ⟨hNM hy, subset_composant hcont (subset_closure hx) hsub hne (subset_closure hy)⟩
  exact hNt.not_subsingleton ((hcount x).isTotallyDisconnected N hNc hN)
