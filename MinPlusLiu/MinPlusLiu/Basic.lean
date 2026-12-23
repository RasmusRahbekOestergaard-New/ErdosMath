/-
Min-plus products via sparse modular listing (Yilin Liu, 13 December 2026).
Section 1 and Proposition 4.2: the min-plus product, witnesses, the `n·A + k` encoding of the
least witness and the bit-prefix recurrence (3).
-/
import Mathlib

namespace MinPlusLiu

open Finset

variable {n : ℕ}

section Defs

variable {α : Type*} [LinearOrder α] [Add α]

/-- Section 1: `(A ⋆ B)ᵢⱼ = minₖ (Aᵢₖ + Bₖⱼ)`. -/
def minPlus [NeZero n] (A B : Fin n → Fin n → α) (i j : Fin n) : α :=
  univ.inf' univ_nonempty fun k => A i k + B k j

/-- `k` attains the minimum at `(i, j)`. -/
abbrev IsWitness [NeZero n] (A B : Fin n → Fin n → α) (i j k : Fin n) : Prop :=
  A i k + B k j = minPlus A B i j

theorem minPlus_le [NeZero n] (A B : Fin n → Fin n → α) (i j k : Fin n) :
    minPlus A B i j ≤ A i k + B k j :=
  inf'_le _ (mem_univ k)

theorem exists_isWitness [NeZero n] (A B : Fin n → Fin n → α) (i j : Fin n) :
    ∃ k, IsWitness A B i j k := by
  obtain ⟨k, -, hk⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin n)) fun k => A i k + B k j
  exact ⟨k, hk.symm⟩

/-- A characterisation that avoids unfolding `inf'`. -/
theorem minPlus_eq_iff [NeZero n] (A B : Fin n → Fin n → α) (i j : Fin n) (m : α) :
    minPlus A B i j = m ↔ (∀ k, m ≤ A i k + B k j) ∧ ∃ k, A i k + B k j = m := by
  constructor
  · rintro rfl
    exact ⟨minPlus_le A B i j, exists_isWitness A B i j⟩
  · rintro ⟨hle, k, hk⟩
    apply le_antisymm
    · rw [← hk]; exact minPlus_le A B i j k
    · exact le_inf' _ _ fun k _ => hle k

end Defs

/-! ### Proposition 4.2, first step: the least witness through `n·A + k`. -/

section Encoding

variable [NeZero n] (A B : Fin n → Fin n → ℤ)

/-- The least witness at `(i, j)`. -/
noncomputable def leastWitness (i j : Fin n) : Fin n :=
  (univ.filter fun k => IsWitness A B i j k).min' (by
    obtain ⟨k, hk⟩ := exists_isWitness A B i j
    exact ⟨k, by simpa using hk⟩)

theorem leastWitness_isWitness (i j : Fin n) : IsWitness A B i j (leastWitness A B i j) := by
  have := min'_mem (univ.filter fun k => IsWitness A B i j k) (by
    obtain ⟨k, hk⟩ := exists_isWitness A B i j
    exact ⟨k, by simpa using hk⟩)
  simp only [mem_filter, mem_univ, true_and] at this
  exact this

theorem leastWitness_le (i j k : Fin n) (hk : IsWitness A B i j k) : leastWitness A B i j ≤ k :=
  min'_le _ _ (by simpa using hk)

/-- Proof of Proposition 4.2: «Use `nAᵢₖ + k` and `nBₖⱼ`». The transformed minimum is
`n·(A ⋆ B)ᵢⱼ + k₀` with `k₀` the least witness. -/
theorem minPlus_encode (i j : Fin n) :
    minPlus (fun i k => (n : ℤ) * A i k + (k : ℕ)) (fun k j => (n : ℤ) * B k j) i j =
      n * minPlus A B i j + (leastWitness A B i j : ℕ) := by
  rw [minPlus_eq_iff]
  set m := minPlus A B i j
  set k₀ := leastWitness A B i j
  have hk₀ := leastWitness_isWitness A B i j
  refine ⟨fun k => ?_, k₀, ?_⟩
  · have hle : m ≤ A i k + B k j := minPlus_le A B i j k
    have hk0n : ((k₀ : ℕ) : ℤ) < n := by exact_mod_cast k₀.isLt
    rcases hle.lt_or_eq with hlt | heq
    · have : m + 1 ≤ A i k + B k j := hlt
      have h0 : (0 : ℤ) ≤ (k : ℕ) := by positivity
      nlinarith
    · have : k₀ ≤ k := leastWitness_le A B i j k heq.symm
      have : ((k₀ : ℕ) : ℤ) ≤ (k : ℕ) := by exact_mod_cast this
      rw [show (n : ℤ) * A i k + (k : ℕ) + n * B k j = n * (A i k + B k j) + (k : ℕ) by ring,
        ← heq]
      linarith
  · rw [show (n : ℤ) * A i k₀ + (k₀ : ℕ) + n * B k₀ j = n * (A i k₀ + B k₀ j) + (k₀ : ℕ) by ring,
      hk₀]

/-- «Euclidean division by `n` gives the original minimum as quotient and its least attaining
index as remainder, even for negative minima.» -/
theorem minPlus_encode_ediv (i j : Fin n) :
    minPlus (fun i k => (n : ℤ) * A i k + (k : ℕ)) (fun k j => (n : ℤ) * B k j) i j / n =
      minPlus A B i j := by
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hk : ((leastWitness A B i j : ℕ) : ℤ) < n := by exact_mod_cast (leastWitness A B i j).isLt
  rw [minPlus_encode, add_comm, Int.add_mul_ediv_left _ _ hn.ne',
    Int.ediv_eq_zero_of_lt (by positivity) hk, zero_add]

theorem minPlus_encode_emod (i j : Fin n) :
    minPlus (fun i k => (n : ℤ) * A i k + (k : ℕ)) (fun k j => (n : ℤ) * B k j) i j % n =
      (leastWitness A B i j : ℕ) := by
  have hk : ((leastWitness A B i j : ℕ) : ℤ) < n := by exact_mod_cast (leastWitness A B i j).isLt
  rw [minPlus_encode, add_comm, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by positivity) hk]

end Encoding

/-! ### Proposition 4.2, recurrence (3): reading one more bit. -/

section Recurrence

variable [NeZero n] (X Y : Fin n → Fin n → ℤ) (a b : Fin n → Fin n → ℤ)

/-- Equation (3): with `X' = 2X + a`, `Y' = 2Y + b` and bits `a, b ∈ {0, 1}`,
`C'ᵢⱼ = 2Cᵢⱼ + min_{k : Xᵢₖ + Yₖⱼ = Cᵢⱼ} (aᵢₖ + bₖⱼ)` where `C = X ⋆ Y`. -/
theorem minPlus_bit_step (ha : ∀ i k, 0 ≤ a i k ∧ a i k ≤ 1) (hb : ∀ k j, 0 ≤ b k j ∧ b k j ≤ 1)
    (i j : Fin n) :
    minPlus (fun i k => 2 * X i k + a i k) (fun k j => 2 * Y k j + b k j) i j =
      2 * minPlus X Y i j +
        (univ.filter fun k => IsWitness X Y i j k).inf'
          (by obtain ⟨k, hk⟩ := exists_isWitness X Y i j; exact ⟨k, by simpa using hk⟩)
          (fun k => a i k + b k j) := by
  set S := univ.filter fun k => IsWitness X Y i j k
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := exists_isWitness X Y i j; exact ⟨k, by simpa [S] using hk⟩
  set μ := S.inf' hS fun k => a i k + b k j
  rw [minPlus_eq_iff]
  refine ⟨fun k => ?_, ?_⟩
  · have hle := minPlus_le X Y i j k
    rcases hle.lt_or_eq with hlt | heq
    · -- a larger prefix sum contributes at least `2C + 2`
      obtain ⟨k₁, hk₁, -⟩ := exists_mem_eq_inf' hS fun k => a i k + b k j
      have hμ : μ ≤ 2 := by
        have := inf'_le (fun k => a i k + b k j) hk₁
        have := ha i k₁; have := hb k₁ j
        linarith
      have := ha i k; have := hb k j
      have : minPlus X Y i j + 1 ≤ X i k + Y k j := hlt
      linarith
    · have hkS : k ∈ S := by simpa [S, IsWitness] using heq.symm
      have := inf'_le (fun k => a i k + b k j) hkS
      linarith
  · obtain ⟨k₁, hk₁, hμ⟩ := exists_mem_eq_inf' hS fun k => a i k + b k j
    refine ⟨k₁, ?_⟩
    have hw : X i k₁ + Y k₁ j = minPlus X Y i j := by simpa [S, IsWitness] using hk₁
    change 2 * X i k₁ + a i k₁ + (2 * Y k₁ j + b k₁ j) = 2 * minPlus X Y i j + μ
    have : μ = a i k₁ + b k₁ j := hμ
    rw [this, ← hw]; ring

end Recurrence

end MinPlusLiu
