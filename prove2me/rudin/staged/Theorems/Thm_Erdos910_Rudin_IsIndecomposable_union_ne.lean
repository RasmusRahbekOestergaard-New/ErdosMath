import Mathlib
import Definitions.Def_Rudin_Continua

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [MetricSpace E]
variable {K : Set E} {p q : E}

theorem Erdos910.Rudin.IsIndecomposable.union_ne {A B : Set E} (hK : IsIndecomposable K) (hA : IsContinuum A)
    (hB : IsContinuum B) (hAK : A ≠ K) (hBK : B ≠ K) (hAB : (A ∩ B).Nonempty) :
    IsContinuum (A ∪ B) ∧ A ∪ B ≠ K := by sorry
