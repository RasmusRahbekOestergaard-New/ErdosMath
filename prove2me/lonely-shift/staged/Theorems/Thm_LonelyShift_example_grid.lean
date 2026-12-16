import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.Def_LonelyShift

theorem LonelyShift.example_grid : LonelyShift.exampleSpeeds.card = 15 ∧ (∀ v ∈ LonelyShift.exampleSpeeds, ¬31 ∣ v) ∧
    (LonelyShift.exampleSpeeds.image (LonelyShift.cls 31)).card = 15 ∧
    ∀ u ∈ LonelyShift.exampleSpeeds, ∀ a : Fin 31, u*a.val%31 = 1 →
      ∃ v ∈ LonelyShift.exampleSpeeds, let r := v*(16*u*a.val+15) % (31*16*u)
                          r < 31*u ∨ 15*31*u < r := by sorry
