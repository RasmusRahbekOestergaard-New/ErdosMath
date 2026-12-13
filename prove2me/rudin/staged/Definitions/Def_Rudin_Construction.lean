import Mathlib
import Definitions.Def_Rudin_Interface

open Set Metric Topology Cardinal Ordinal Order

namespace Erdos910.Rudin

section Card

variable {X : Type} [MetricSpace X] [TopologicalSpace.SeparableSpace X]

end Card

namespace RudinContinuum

variable {E : Type} [MetricSpace E] (R : RudinContinuum E)

variable {R}

open Classical in
/-- One step of the induction: any successor data satisfying the specification. -/
noncomputable def step (t : R.Tgt) (s : St E) : St E :=
  if h : ∃ s', R.Inv s' ∧ Mono s s' ∧ R.Handled t s s' then Classical.choose h else s

variable (R)

/-- Rudin's data `(A_β, Z_β, 𝒦_β)` for every ordinal `β`. -/
noncomputable def stage (g : Ordinal.{0} → R.Tgt) (o : Ordinal.{0}) : St E :=
  Ordinal.limitRecOn o R.init (fun α s => step (g α) s)
    (fun β _ f => ⟨⋃ α, ⋃ h : α < β, (f α h).A, ⋃ α, ⋃ h : α < β, (f α h).Z,
      ⋃ α, ⋃ h : α < β, (f α h).𝒦⟩)

variable {R} (g : Ordinal.{0} → R.Tgt)

variable (R)

/-- Rudin's set `M = ⋃_{α < ω₁} A_α`. -/
noncomputable def M : Set E := ⋃ α, ⋃ _ : α < ω₁, (R.stage g α).A

variable {R}

variable {g}

end RudinContinuum

end Erdos910.Rudin
