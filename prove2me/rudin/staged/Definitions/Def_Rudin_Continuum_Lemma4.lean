import Mathlib
import Definitions.Def_Rudin_Continuum_Indec

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

variable {E : Type} [MetricSpace E]

namespace Lemma4

/-- `X` is open relative to `I`. -/
def RelOpen (I X : Set E) : Prop := ∃ O, IsOpen O ∧ X = I ∩ O

variable {ι : Type*} (c : ι → Set E)

open Classical in
/-- One step: deal with one more member of the family. -/
def step (p : Set E × Set E) : Option ι → Set E × Set E
  | none => p
  | some i =>
    if (c i ∩ p.1).Nonempty then (if (c i ∩ p.2).Nonempty then p else (p.1 ∪ c i, p.2))
    else (p.1, p.2 ∪ c i)

/-- Two disjoint relatively open sets. -/
def Inv (I : Set E) (p : Set E × Set E) : Prop :=
  RelOpen I p.1 ∧ RelOpen I p.2 ∧ Disjoint p.1 p.2

variable {c}

end Lemma4

namespace RudinSeq

variable (Q : RudinSeq E)

end RudinSeq

end

end Erdos910.Rudin
