import Mathlib
import Definitions.Def_E617_Pairs

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Erdos617.cover_two_alpha2 {S A : Finset V} {b c : V} (hAS : A ⊆ S) (hb : b ∈ S) (hc : c ∈ S)
    (hbA : b ∉ A) (hcA : c ∉ A) (hbc : b ≠ c) (nbc : ¬ G.Adj b c) (hα : AlphaLe G S 2) :
    A.card ≤ dg G b A + dg G c A := by sorry
