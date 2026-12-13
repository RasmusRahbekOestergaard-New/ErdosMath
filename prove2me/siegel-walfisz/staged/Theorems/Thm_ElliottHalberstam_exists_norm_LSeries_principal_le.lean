import Mathlib
import Definitions.Def_EH_DirichletSeriesBounds

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_norm_LSeries_principal_le :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (s : ℂ), 1 < s.re →
      ‖LSeries (fun n ↦ (1 : DirichletCharacter ℂ q) (n : ZMod q)) s‖
        ≤ 2 / ‖s - 1‖ + C * (1 + Real.log (q * ‖s‖)) := by sorry
