import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_ThetaForm

open Finset Real ArithmeticFunction
open ElliottHalberstam
open ElliottHalberstam in
theorem solution (x : ℝ) (q : ℕ) (a : ZMod q) :
    psiMod x q a - thetaMod x q a = ∑ n ∈ properPowers ⌊x⌋₊ q a, Λ n := by
  have h1 := sum_filter_add_sum_filter_not
    ({n ∈ Ioc (0 : ℕ) ⌊x⌋₊ | ((n : ℕ) : ZMod q) = a}) Nat.Prime (fun n ↦ Λ n)
  rw [filter_filter, filter_filter] at h1
  have h2 : ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ((n : ℕ) : ZMod q) = a ∧ n.Prime, Λ n
      = thetaMod x q a :=
    sum_congr rfl fun n hn ↦ vonMangoldt_apply_prime (mem_filter.1 hn).2.2
  have h3 : ∑ n ∈ properPowers ⌊x⌋₊ q a, Λ n
      = ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ((n : ℕ) : ZMod q) = a ∧ ¬ n.Prime, Λ n := by
    rw [properPowers, ← filter_filter]
    exact sum_filter_of_ne fun n _ hne ↦ vonMangoldt_ne_zero_iff.1 hne
  rw [psiMod, ← h1, h2, h3]
  ring
