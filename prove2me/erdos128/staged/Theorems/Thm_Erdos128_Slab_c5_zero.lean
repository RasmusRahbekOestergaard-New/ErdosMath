import Mathlib
import Definitions.Def_E128_Slab

open Erdos128
open Erdos128.Slab
open Finset

theorem Erdos128.Slab.c5_zero (m0 m1 m2 m3 m4 : ℝ) (h0 : 0 ≤ m0) (h1 : 0 ≤ m1) (h2 : 0 ≤ m2) (h3 : 0 ≤ m3)
    (h4 : 0 ≤ m4) (hs : m0 + m1 + m2 + m3 + m4 = 1)
    (hP1 : m1 + m3 ≤ m0 + m2) (hP4 : m4 + m1 ≤ m0 + m2) :
    ∃ z0 z1 z2 z3 z4 : ℝ, (0 ≤ z0 ∧ z0 ≤ m0) ∧ (0 ≤ z1 ∧ z1 ≤ m1) ∧ (0 ≤ z2 ∧ z2 ≤ m2) ∧
      (0 ≤ z3 ∧ z3 ≤ m3) ∧ (0 ≤ z4 ∧ z4 ≤ m4) ∧ z0 + z1 + z2 + z3 + z4 = 1 / 2 ∧
      z0 * z1 + z1 * z2 + z2 * z3 + z3 * z4 + z4 * z0 ≤
        max 0 (1 / 50 - 3 / 20 * (m0 + m2 - 2 / 5)) := by sorry
