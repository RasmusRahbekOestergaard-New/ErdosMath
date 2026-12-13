import Mathlib
import Definitions.Def_TP_ThreePrimes_ZetaPole

open Complex Filter Topology LSeries
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes

theorem ThreePrimes.poleB_eq_LSeries {s : ℂ} (hs : 1 < s.re) : poleB s = LSeries vmSub s := by sorry
