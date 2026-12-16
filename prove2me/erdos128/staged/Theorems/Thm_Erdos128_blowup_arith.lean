import Mathlib
import Definitions.Def_E128_Blowup

open Erdos128
open SimpleGraph Finset

theorem Erdos128.blowup_arith (b0 b1 b2 b3 b4 : ℕ)
    (h3 : b2 + b4 ≤ b4 + b1)
    (h4 : b3 + b0 ≤ b4 + b1) (hle : b1 ≤ b4) (hs : 2 * (b1 + b4) + 1 < b0 + b1 + b2 + b3 + b4) :
    2 * ((b0 + b1 + b2 + b3 + b4) / 2 - (b1 + b4)) ≤ b2 ∧
      50 * (((b0 + b1 + b2 + b3 + b4) / 2 - (b1 + b4)) * b1) ≤ (b0 + b1 + b2 + b3 + b4) ^ 2 := by sorry
