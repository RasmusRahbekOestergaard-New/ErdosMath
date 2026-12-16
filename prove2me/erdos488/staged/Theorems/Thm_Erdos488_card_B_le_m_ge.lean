import Mathlib
import Definitions.Def_E488_Counting

open Finset
open scoped Classical
open Erdos488
variable (T : ℕ)

theorem Erdos488.card_B_le_m_ge (hT : 1 ≤ T) {U : Finset ℕ} (hU : ∀ u ∈ U, u ∈ S ∧ T < u) :
    (mval T U : ℝ) * W * ∑ u ∈ U, (1 / (u : ℝ)) ≤
      #{k ∈ Icc 1 (mval T U) | k ∈ Bset (Aset T)} := by sorry
