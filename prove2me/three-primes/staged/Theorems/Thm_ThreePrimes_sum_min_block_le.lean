import Mathlib
import Definitions.Def_EH_LargeSieve
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.sum_min_block_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {Y : ℝ} (hY : 0 ≤ Y) (g : ℤ → ℝ)
    (hgY : ∀ h, g h ≤ Y) (hgd : ∀ h, g h * distInt (α * h) ≤ 1) (B : ℤ) (t : Finset ℤ)
    (ht : t ⊆ Ioc B (B + (q / 2 : ℕ))) :
    ∑ h ∈ t, g h ≤ 2 * Y + 4 * q * (1 + Real.log (2 * q)) := by sorry
