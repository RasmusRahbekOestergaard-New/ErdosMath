import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.Def_LonelyShift

theorem LonelyShift.obstruction {k q M : ℕ} {S : Finset ℕ} (hk2 : 2 ≤ k) (hp : q.Prime) (hk : k < q) (hu : q ≤ 2*k)
    (hn : ∀ v ∈ S, ¬ q ∣ v) (hm : M ∈ S) (hmax : ∀ v ∈ S, v ≤ M)
    (unique : ∀ v ∈ S, LonelyShift.cls q v = LonelyShift.cls q M → v = M) (fail : ¬ LonelyShift.Lonely k S) :
    ∃ v ∈ S, q ∣ v + 2*M ∧ (2*k-q)*M < (q-k)*v := by sorry
