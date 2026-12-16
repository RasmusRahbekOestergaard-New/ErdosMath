import Mathlib
import Definitions.Def_E128_Grotzsch

open Erdos128
open Erdos128.Slab
open Finset

theorem Erdos128.Slab.grotzsch_Hstar (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 5 * a + 5 * b + c = 1) (hc6 : c ≤ 1 / 6)
    (hreg : 2 * b + 3 * c / 25 ≤ 7 / 50) :
    ∃ y : Fin 11 → ℝ,
      (∀ v, 0 ≤ y v ∧ y v ≤ (![a, a, a, a, a, b, b, b, b, b, c] : Fin 11 → ℝ) v) ∧
      ∑ v, y v = 1 / 2 ∧ edgeW grotzsch y ≤ 1 / 50 := by sorry
