import Mathlib
import Definitions.Def_TP_ThreePrimes_Arcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical
open ThreePrimes
theorem solution {n : ℕ} (hn : 0 < n) {m : ℤ} (hm : ¬ (n : ℤ) ∣ m) :
    1 / (n : ℝ) ≤ distInt ((m : ℝ) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold distInt
  set r := round ((m : ℝ) / n)
  have hne : m - r * n ≠ 0 := by
    intro h; exact hm ⟨r, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((m - r * n : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have : (m : ℝ) / n - r = ((m - r * n : ℤ) : ℝ) / n := by
    push_cast; field_simp
  rw [this, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right h1 hn'.le
