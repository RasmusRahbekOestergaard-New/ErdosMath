import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.Def_LonelyShift

theorem LonelyShift.smallPrime {k q M : ℕ} {S : Finset ℕ} (hk : 2 ≤ k) (hp : q.Prime) (hlo : k < q) (hu : 2*q ≤ 3*k)
    (hn : ∀ v ∈ S, ¬ q ∣ v) (hm : M ∈ S) (hmax : ∀ v ∈ S, v ≤ M)
    (unique : ∀ v ∈ S, LonelyShift.cls q v = LonelyShift.cls q M → v = M) : LonelyShift.Lonely k S := by sorry
