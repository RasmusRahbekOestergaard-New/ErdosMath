import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.Def_LonelyShift

theorem LonelyShift.all_pivots {k q u : ℕ} {S : Finset ℕ} (hk : 2 ≤ k) (hp : q.Prime) (hq : q+1 = 2*k)
    (hc : S.card ≤ k-1) (hn : ∀ v ∈ S, ¬ q ∣ v)
    (hu : u ∈ S) (fail : ¬ LonelyShift.Lonely k S) :
    ∃ a : ℕ, a < q ∧ u*a%q = 1 ∧ ∃ v ∈ S,
      (q-v*a%q)*k*u < (q-k)*v + q*u := by sorry
