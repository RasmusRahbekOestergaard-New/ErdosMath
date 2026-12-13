import Mathlib
import Definitions.Def_Rudin_Continuum_Lemma3

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
set_option linter.unusedSectionVars false
variable {A B : Set E} {U : Section Q} {r : ℝ} {Ω : ℕ → ℝ × ℝ} {f : ℕ → St}
variable (hr : 0 < r) (hI : ∀ n, Inv A B U r Ω (f n)) (hR : ∀ n, Rel (f n) (f (n + 1)))
include hr hI hR

theorem Erdos910.Rudin.Plane.TT_star (hΩ : ∀ q₁ q₂ : ℚ, ∃ m, Ω m = ((q₁ : ℝ), (q₂ : ℝ)))
    (hTb : ∀ m k, BTask U Ω m k (f (2 * Nat.pair m k + 1 + 1)))
    {S : Set E} (hS : IsSeparator Q.I S) (hSB : Disjoint S B) {X : Section Q}
    (hX : X.IsStrip U) : ∃ Y : Section Q, Y.IsStrip X ∧ Y.carrier ∩ TT U r f ∩ S = ∅ := by sorry
