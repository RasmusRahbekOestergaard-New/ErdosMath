import Mathlib
import Definitions.Def_E617_Tools

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.peel_alpha {W B : Finset V} {s : ℕ} (hA : Adm G W) (hα : AlphaLe G W (s + 1)) (hs : s ≤ 4)
    (hBW : B ⊆ W) (hB : B.card = 6) (hq : Clq G B) : AlphaLe G (W \ B) s := by sorry
