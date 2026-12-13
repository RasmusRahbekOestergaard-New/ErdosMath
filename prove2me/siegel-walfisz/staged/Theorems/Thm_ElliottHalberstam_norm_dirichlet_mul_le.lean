import Mathlib
import Definitions.Def_EH_LargeSieve

open Finset

theorem ElliottHalberstam.norm_dirichlet_mul_le (K : ℕ) (β : ℝ) :
    ‖∑ k ∈ range K, eC (k * β)‖ * (2 * distInt β) ≤ 1 := by sorry
