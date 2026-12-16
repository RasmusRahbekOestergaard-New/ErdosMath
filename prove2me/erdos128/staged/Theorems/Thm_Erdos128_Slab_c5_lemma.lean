import Mathlib
import Definitions.Def_E128_Slab

open Erdos128
open Erdos128.Slab
open Finset

theorem Erdos128.Slab.c5_lemma (m : Fin 5 → ℝ) (hm0 : ∀ j, 0 ≤ m j) (hm1 : ∑ j, m j = 1) (i₀ : Fin 5) :
    ∃ z : Fin 5 → ℝ, (∀ j, 0 ≤ z j ∧ z j ≤ m j) ∧ ∑ j, z j = 1 / 2 ∧
      e5 z ≤ max 0 (1 / 50 - 3 / 20 * (m i₀ + m (i₀ + 2) - 2 / 5)) := by sorry
