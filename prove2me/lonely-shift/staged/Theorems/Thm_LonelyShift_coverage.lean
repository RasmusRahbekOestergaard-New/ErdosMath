import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.Def_LonelyShift

theorem LonelyShift.coverage {k q : ℕ} {S : Finset ℕ} (hp : q.Prime) (hb : q ≤ 2*k) (hn : ∀ v ∈ S, ¬ q ∣ v)
    (fail : ¬ LonelyShift.Lonely k S) :
    Finset.Icc 1 ((q-1)/2) ⊆ S.image (LonelyShift.cls q) := by sorry
