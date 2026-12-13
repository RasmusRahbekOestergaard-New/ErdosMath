import Mathlib
import Definitions.Def_Rudin_Continua

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [MetricSpace E]
variable {K : Set E} {p q : E}
theorem solution {A B : Set E} (hK : IsIndecomposable K) (hA : IsContinuum A)
    (hB : IsContinuum B) (hAK : A ≠ K) (hBK : B ≠ K) (hAB : (A ∩ B).Nonempty) :
    IsContinuum (A ∪ B) ∧ A ∪ B ≠ K := by
  have hU : IsContinuum (A ∪ B) :=
    ⟨hA.1.union hB.1, ⟨hA.2.nonempty.mono subset_union_left,
      hA.2.isPreconnected.union' hAB hB.2.isPreconnected⟩⟩
  refine ⟨hU, fun h => ?_⟩
  rcases hK.2 A B hA hB h with h' | h'
  exacts [hAK h', hBK h']
