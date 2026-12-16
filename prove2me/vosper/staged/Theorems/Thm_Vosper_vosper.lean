import Mathlib.Combinatorics.Additive.CauchyDavenport
import Definitions.Def_Vosper

open Finset Pointwise

theorem Vosper.vosper {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)} (ha : 2 ≤ #A) (hb : 2 ≤ #B)
    (he : #(A + B) = #A + #B - 1) (ht : #(A + B) + 2 ≤ p) :
    ∃ d : ZMod p, d ≠ 0 ∧ ∃ a b, A = Vosper.progression a d #A ∧ B = Vosper.progression b d #B := by sorry
