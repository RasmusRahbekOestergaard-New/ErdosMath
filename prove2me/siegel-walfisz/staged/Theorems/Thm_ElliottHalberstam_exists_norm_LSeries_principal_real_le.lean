import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_norm_LSeries_principal_real_le :
    ∃ C ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (x : ℝ), 0 < x → x ≤ 1 →
      ‖LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ q) n) (1 + x)‖
        ≤ C * (1 + Real.log q) / x := by sorry
