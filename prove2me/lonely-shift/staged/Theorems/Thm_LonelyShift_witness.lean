import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.Def_LonelyShift

theorem LonelyShift.witness {k q a M b : ℕ} {S : Finset ℕ} (hk : 0 < k) (hq : 0 < q) (hm : 0 < M)
    (hn : 0 < a*k*M+b)
    (bounds : ∀ v ∈ S, q*M ≤ (v*a%q)*k*M+b*v ∧
      (v*a%q)*k*M+b*v+q*M ≤ q*k*M) : LonelyShift.Lonely k S := by sorry
