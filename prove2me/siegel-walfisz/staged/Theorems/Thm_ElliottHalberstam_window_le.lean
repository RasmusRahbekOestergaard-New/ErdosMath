import Mathlib
import Definitions.Def_EH_LargeSieve

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.window_le (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (H : ℕ) :
    H * ∑ t ∈ Ico H (2 * H), g t ≤ ∑ k ∈ range (2 * H), ∑ l ∈ range (2 * H), g (k + l) := by sorry
