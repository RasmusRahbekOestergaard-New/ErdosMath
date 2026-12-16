import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.Def_LonelyShift

theorem LonelyShift.endpoint {k q M : ℕ} {S : Finset ℕ} (hk : 2 ≤ k) (hp : q.Prime) (hq : q+1 = 2*k)
    (hc : S.card ≤ k-1) (hn : ∀ v ∈ S, ¬ q ∣ v)
    (hm : M ∈ S) (hmax : ∀ v ∈ S, v ≤ M) (fail : ¬ LonelyShift.Lonely k S) :
    ∃ v ∈ S, q ∣ v + 2*M ∧ M < (k-1)*v := by sorry
