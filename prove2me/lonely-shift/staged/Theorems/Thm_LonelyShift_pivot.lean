import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.Def_LonelyShift

theorem LonelyShift.pivot {k q a u : ℕ} {S : Finset ℕ} (hk : 0 < k) (hlo : k < q) (hu : q ≤ 2*k) (pos : 0 < u)
    (nonzero : ∀ v ∈ S, 0 < v*a%q)
    (first : ∀ v ∈ S, v*a%q = 1 → u ≤ v)
    (budget : ∀ v ∈ S, (q-k)*v + q*u ≤ (q-v*a%q)*k*u) : LonelyShift.Lonely k S := by sorry
