import Mathlib
import Definitions.Def_Rudin_Continuum_Existence
import Definitions.Def_Rudin_Continuum_Indec

section
open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

namespace Chain

variable (Γ : Chain E)

theorem isCompact_link {i : ℕ} (hi : i < Γ.len) : IsCompact (Γ.link i) := by
  obtain ⟨f, hf, -, hrange⟩ := Γ.isTwoCell i hi
  rw [← hrange]
  exact isCompact_range hf

variable {Γ}

end Chain

namespace RudinSeq

variable (Q : RudinSeq E)

theorem I_subset_star (n : ℕ) : Q.I ⊆ (Q.Γ n).star := iInter_subset _ n

end RudinSeq

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.RudinSeq
variable (Q : RudinSeq E)
theorem solution {C : Set E} (hC : IsClosed C)
    (h : ∀ N, ∃ n ≥ N, ∀ i < (Q.Γ n).len, (C ∩ (Q.Γ n).link i).Nonempty) : Q.I ⊆ C := by
  intro x hx
  rw [← hC.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn, hall⟩ := h N
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (Q.I_subset_star n hx)
  obtain ⟨y, hyC, hyi⟩ := hall i hi
  refine ⟨y, hyC, lt_of_le_of_lt (dist_le_diam_of_mem ((Q.Γ n).isCompact_link hi).isBounded hxi hyi)
    (lt_of_lt_of_le (Q.diam_lt n i hi) ?_)⟩
  refine le_trans ?_ hN.le
  gcongr
