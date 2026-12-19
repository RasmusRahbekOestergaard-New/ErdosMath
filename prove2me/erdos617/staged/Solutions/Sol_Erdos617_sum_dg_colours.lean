import Mathlib
import Definitions.Def_E617_Main

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {n k : ℕ} (χ : Sym2 (Fin n) → Fin k)
theorem solution (x : Fin n) (W : Finset (Fin n)) :
    ∑ c : Fin k, dg (colourGraph χ c) x W = (W.erase x).card := by
  unfold dg
  rw [Finset.sum_comm]
  have h : ∀ y ∈ W, (∑ c : Fin k, if (colourGraph χ c).Adj x y then 1 else 0)
      = if x ≠ y then 1 else 0 := by
    intro y _
    by_cases hxy : x = y
    · simp [colourGraph_adj, hxy]
    · simp [colourGraph_adj, hxy]
  rw [Finset.sum_congr rfl h, ← Finset.card_filter, Finset.filter_ne]
