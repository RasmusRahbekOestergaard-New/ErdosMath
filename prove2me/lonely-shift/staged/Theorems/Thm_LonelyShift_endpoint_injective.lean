import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.Def_LonelyShift

theorem LonelyShift.endpoint_injective {k q : ℕ} {S : Finset ℕ} (hp : q.Prime) (hq : q+1 = 2*k) (hc : S.card ≤ k-1)
    (hn : ∀ v ∈ S, ¬ q ∣ v) (fail : ¬ LonelyShift.Lonely k S) :
    Set.InjOn (LonelyShift.cls q) (↑S : Set ℕ) := by sorry
