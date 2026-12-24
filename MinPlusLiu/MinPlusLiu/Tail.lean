/-
Section 10 (Las Vegas bound): from the `2⁻ᵗ` tail to the expectation and the union bound.

* `sum_le_card_of_tail`: if a natural-valued `X` on a finite sample space satisfies
  `P(X ≥ t) ≤ 2⁻ᵗ` for every `t ≥ 1`, then `E[X] ≤ 1` ("the expected number of negatives is at
  most `n²`", summing over the `n²` outputs).
* `union_bound_clog`: `n² · n³⁸ ≤ 2^{40⌈log₂ n⌉}`, i.e. `n² · 2^{−40⌈log₂ n⌉} ≤ n^{−38}` ("except
  with probability at most `n^{−38}`, every original output has at most `40⌈log n⌉` negatives").
-/
import Mathlib

namespace MinPlusLiu

open Finset

/-- Section 10: a tail bound `2ᵗ · #{X ≥ t} ≤ #Ω` for all `t ≥ 1` gives `∑_{x ∈ Ω} X x ≤ #Ω`,
that is `E[X] ≤ 1` under the uniform measure. -/
theorem sum_le_card_of_tail {α : Type*} (Ω : Finset α) (X : α → ℕ)
    (htail : ∀ t, 1 ≤ t → 2 ^ t * (Ω.filter (fun x => t ≤ X x)).card ≤ Ω.card) :
    ∑ x ∈ Ω, X x ≤ Ω.card := by
  set M := Ω.sup X
  -- layer cake: `X x = #{t ∈ [1, M] : t ≤ X x}`
  have hlayer : ∀ x ∈ Ω, X x = ((Icc 1 M).filter (fun t => t ≤ X x)).card := by
    intro x hx
    have hxM : X x ≤ M := Finset.le_sup hx
    have : (Icc 1 M).filter (fun t => t ≤ X x) = Icc 1 (X x) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [this, Nat.card_Icc]; omega
  have hswap : ∑ x ∈ Ω, X x = ∑ t ∈ Icc 1 M, (Ω.filter (fun x => t ≤ X x)).card := by
    rw [Finset.sum_congr rfl hlayer]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  -- `∑_{t=1}^M #Ω / 2ᵗ ≤ #Ω`
  have hreal : (∑ t ∈ Icc 1 M, ((Ω.filter (fun x => t ≤ X x)).card : ℝ)) ≤ Ω.card := by
    have hb : ∀ t ∈ Icc 1 M, ((Ω.filter (fun x => t ≤ X x)).card : ℝ) ≤ Ω.card * (1 / 2) ^ t := by
      intro t ht
      have h1 := htail t (Finset.mem_Icc.mp ht).1
      have h2 : (2 : ℝ) ^ t * (Ω.filter (fun x => t ≤ X x)).card ≤ Ω.card := by exact_mod_cast h1
      rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    have hgeom : ∀ K, ∑ t ∈ Icc 1 K, (1 / 2 : ℝ) ^ t = 1 - (1 / 2) ^ K := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]; ring
    calc (∑ t ∈ Icc 1 M, ((Ω.filter (fun x => t ≤ X x)).card : ℝ))
        ≤ ∑ t ∈ Icc 1 M, (Ω.card : ℝ) * (1 / 2) ^ t := Finset.sum_le_sum hb
      _ = Ω.card * (1 - (1 / 2) ^ M) := by rw [← Finset.mul_sum, hgeom]
      _ ≤ Ω.card := by
          have : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
          have : (0 : ℝ) ≤ Ω.card := Nat.cast_nonneg _
          nlinarith
  exact_mod_cast hreal

/-- Section 10, union bound: `n² · n³⁸ ≤ 2^{40⌈log₂ n⌉}`, so the `n²` outputs together exceed
`40⌈log₂ n⌉` negatives with probability at most `n² 2^{−40⌈log₂ n⌉} ≤ n^{−38}`. -/
theorem union_bound_clog (n : ℕ) : n ^ 2 * n ^ 38 ≤ 2 ^ (40 * Nat.clog 2 n) := by
  rw [← pow_add, pow_mul']
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) n) 40

end MinPlusLiu
