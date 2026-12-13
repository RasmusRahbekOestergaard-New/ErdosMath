import Mathlib
import Definitions.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_vonMangoldt_not_coprime_le_sq {x : ℝ} (hx : 2 < x) {q : ℕ} (hq : 1 ≤ q)
    (hqx : (q : ℝ) ≤ x) :
    ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n ≤ 3 * Real.log x ^ 2 := by sorry
