import Erdos488.Analytic

/-!
# Erdős Problem 488 is false

`Erdos488.Statement` is `erdos_488` from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/488.lean`), copied verbatim. `Erdos488.not_statement` proves
its negation.

The witness: `T` and `Z` from `exists_good_T`, `A` = the 61-smooth numbers in `(T, 67T - 1]`,
`n = 67T - 1`, and `m = (n + 1)·P·∏_{u} u` over the smooth `u ∈ (T, Z]`. The proof is an
existence proof; it does not compute `T`.
-/

open Finset

open scoped Classical

namespace Erdos488

/-- Erdős Problem 488, exactly as `erdos_488` in formal-conjectures. -/
def Statement : Prop := ∀ (A : Finset ℕ), A.Nonempty →
    0 ∉ A → 1 ∉ A →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    ∀ᵉ (n : ℕ) (m > n), A.max ≤ n →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        2 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n

/-- **Erdős Problem 488 has a negative answer.** -/
theorem not_statement : ¬ Statement := by
  intro h
  obtain ⟨T, Z, hT, hgood⟩ := exists_good_T
  set U : Finset ℕ := {u ∈ Ioc T Z | u ∈ S} with hUdef
  have hU : ∀ u ∈ U, u ∈ S ∧ T < u := by
    intro u hu
    simp only [U, mem_filter, mem_Ioc] at hu
    exact ⟨hu.2, hu.1.1⟩
  set A := Aset T
  set n := 67 * T - 1
  set m := mval T U
  have hAmem : ∀ a ∈ A, T < a ∧ a ≤ n ∧ a ∈ S := by
    intro a ha
    simp only [A, Aset, mem_filter, mem_Ioc] at ha
    exact ⟨ha.1.1, ha.1.2, ha.2⟩
  have hAne : A.Nonempty := by
    refine ⟨2 ^ (Nat.log 2 T + 1), ?_⟩
    have h1 : T < 2 ^ (Nat.log 2 T + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
    have h2 : 2 ^ Nat.log 2 T ≤ T := Nat.pow_log_le_self 2 (by omega)
    simp only [A, Aset, mem_filter, mem_Ioc]
    refine ⟨⟨h1, ?_⟩, two_pow_mem_S _⟩
    rw [pow_succ]
    omega
  have h0 : 0 ∉ A := fun h => by have := hAmem 0 h; omega
  have h1 : 1 ∉ A := fun h => by have := hAmem 1 h; omega
  have hmax : A.max ≤ (n : WithBot ℕ) :=
    Finset.max_le fun a ha => WithBot.coe_le_coe.2 (hAmem a ha).2.1
  have hmn : n < m := lt_mval T fun u hu => (hU u hu).1
  have key := h A hAne h0 h1 n m hmn hmax
  replace key : (#{k ∈ Icc 1 m | k ∈ Bset A} : ℚ) / m < 2 * #{k ∈ Icc 1 n | k ∈ Bset A} / n := by
    convert key using 5 <;> simp [Bset]
  rw [card_B_le_n T hT] at key
  have keyR := (Rat.cast_lt (K := ℝ)).2 key
  push_cast at keyR
  -- the two sides in ℝ
  have hn : (n : ℝ) = 67 * T - 1 := by
    simp only [n]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hnpos : (0 : ℝ) < n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlow := card_B_le_m_ge T hT hU
  have hF : F T Z = ∑ u ∈ U, (1 / (u : ℝ)) := rfl
  have hA : 2 * (#A : ℝ) / n ≤ W * F T Z := by
    rw [div_le_iff₀ hnpos, hn]; linarith
  have hB : W * F T Z ≤ (#{k ∈ Icc 1 m | k ∈ Bset A} : ℝ) / m := by
    rw [le_div_iff₀ hmpos, hF]; linarith
  linarith

end Erdos488
