import Mathlib
import Definitions.Def_Rudin_Continuum_Lemma4

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.Lemma4

theorem Erdos910.Rudin.exists_sub_separator {I : Set E} (hI : IsClosed I) {ι : Type*} [Countable ι]
    (c : ι → Set E) (hc : ∀ i, ∃ O, IsOpen O ∧ c i = I ∩ O) {R : Set E}
    (hR : IsSeparator I R) :
    ∃ S ⊆ R, IsSeparator I S ∧ ∃ D F : Set E, I \ S = D ∪ F ∧ Disjoint (closure D) F ∧
      Disjoint D (closure F) ∧ ∀ i, (c i ∩ S).Nonempty → (D ∩ c i).Nonempty ∧ (F ∩ c i).Nonempty := by sorry
