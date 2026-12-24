/-
Min-plus products via sparse modular listing (Yilin Liu, 13 December 2026).
Exact steps under the word-RAM breakdown of the integer algorithm on Prove2Me (batch 7): the shift of
Proposition 4.2, the outer bit loop of Theorem 1.1, and the averaging and stage recurrence of Lemma 4.1.
-/
import Mathlib
import MinPlusLiu.Basic
import MinPlusLiu.Filter

namespace MinPlusLiu

open Finset

/-- Proposition 4.2 / end of §4: shifting both operands moves the minimum by the constant and keeps the witnesses. -/
theorem minPlus_add_const {n : ℕ} [NeZero n] (A B : Fin n → Fin n → ℤ) (α β : ℤ) (i j : Fin n) :
    minPlus (fun i k => A i k + α) (fun k j => B k j + β) i j = minPlus A B i j + α + β ∧
      ∀ k, IsWitness (fun i k => A i k + α) (fun k j => B k j + β) i j k ↔ IsWitness A B i j k := by
  have key : minPlus (fun i k => A i k + α) (fun k j => B k j + β) i j = minPlus A B i j + α + β := by
    apply le_antisymm
    · obtain ⟨k, hk⟩ := exists_isWitness A B i j
      have := minPlus_le (fun i k => A i k + α) (fun k j => B k j + β) i j k
      simp only [IsWitness] at hk; beta_reduce at this; linarith
    · obtain ⟨k, hk⟩ := exists_isWitness (fun i k => A i k + α) (fun k j => B k j + β) i j
      have := minPlus_le A B i j k
      simp only [IsWitness] at hk; linarith
  refine ⟨key, fun k => ?_⟩
  simp only [IsWitness, key]
  constructor <;> intro h <;> linarith

/-- Integer part of Theorem 1.1: `L` refinements by recurrence (3), starting from `C = 0`, give `A ⋆ B`. -/
theorem minPlus_prefix_iterate {n : ℕ} [NeZero n] (A B : Fin n → Fin n → ℤ) (L : ℕ)
    (hA : ∀ i k, 0 ≤ A i k ∧ A i k < 2 ^ L) (hB : ∀ k j, 0 ≤ B k j ∧ B k j < 2 ^ L)
    (C : ℕ → Fin n → Fin n → ℤ) (h0 : ∀ i j, C 0 i j = 0)
    (hstep : ∀ t < L, ∀ i j,
      (∃ k, A i k / 2 ^ (L - t) + B k j / 2 ^ (L - t) = C t i j ∧
        C (t + 1) i j = 2 * C t i j + (A i k / 2 ^ (L - t - 1) % 2 + B k j / 2 ^ (L - t - 1) % 2)) ∧
      ∀ k, A i k / 2 ^ (L - t) + B k j / 2 ^ (L - t) = C t i j →
        C (t + 1) i j ≤ 2 * C t i j + (A i k / 2 ^ (L - t - 1) % 2 + B k j / 2 ^ (L - t - 1) % 2)) :
    ∀ i j, C L i j = minPlus A B i j := by
  -- invariant: `C t` is the min-plus product of the prefixes of length `t`
  have inv : ∀ t ≤ L, ∀ i j,
      C t i j = minPlus (fun i k => A i k / 2 ^ (L - t)) (fun k j => B k j / 2 ^ (L - t)) i j := by
    intro t
    induction t with
    | zero =>
      intro _ i j
      have hA0 : (fun i k => A i k / 2 ^ (L - 0)) = fun _ _ => (0 : ℤ) := by
        funext i k; simp only [Nat.sub_zero]
        exact Int.ediv_eq_zero_of_lt (hA i k).1 (hA i k).2
      have hB0 : (fun k j => B k j / 2 ^ (L - 0)) = fun _ _ => (0 : ℤ) := by
        funext k j; simp only [Nat.sub_zero]
        exact Int.ediv_eq_zero_of_lt (hB k j).1 (hB k j).2
      rw [hA0, hB0, h0]
      symm
      apply le_antisymm
      · simpa using minPlus_le (fun _ _ => (0 : ℤ)) (fun _ _ => (0 : ℤ)) i j ⟨0, NeZero.pos n⟩
      · obtain ⟨k, hk⟩ := exists_isWitness (fun _ _ => (0 : ℤ)) (fun _ _ => (0 : ℤ)) i j
        rw [← hk]; simp
    | succ t ih =>
      intro htL i j
      have ht : t < L := htL
      have ih' := ih ht.le
      set s := L - t - 1 with hs
      have hLt : L - t = s + 1 := by omega
      have hLt1 : L - (t + 1) = s := by omega
      set X : Fin n → Fin n → ℤ := fun i k => A i k / 2 ^ (L - t)
      set Y : Fin n → Fin n → ℤ := fun k j => B k j / 2 ^ (L - t)
      set a : Fin n → Fin n → ℤ := fun i k => A i k / 2 ^ s % 2
      set b : Fin n → Fin n → ℤ := fun k j => B k j / 2 ^ s % 2
      have split : ∀ x : ℤ, x / 2 ^ s = 2 * (x / 2 ^ (L - t)) + x / 2 ^ s % 2 := by
        intro x
        rw [hLt, pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity)]
        omega
      have hX : (fun i k => A i k / 2 ^ (L - (t + 1))) = fun i k => 2 * X i k + a i k := by
        funext i k; rw [hLt1]; exact split _
      have hY : (fun k j => B k j / 2 ^ (L - (t + 1))) = fun k j => 2 * Y k j + b k j := by
        funext k j; rw [hLt1]; exact split _
      have ha : ∀ i k, 0 ≤ a i k ∧ a i k ≤ 1 := fun i k =>
        ⟨Int.emod_nonneg _ (by norm_num), by have := Int.emod_lt_of_pos (A i k / 2 ^ s) (by norm_num : (0:ℤ) < 2); simp only [a]; omega⟩
      have hb : ∀ k j, 0 ≤ b k j ∧ b k j ≤ 1 := fun k j =>
        ⟨Int.emod_nonneg _ (by norm_num), by have := Int.emod_lt_of_pos (B k j / 2 ^ s) (by norm_num : (0:ℤ) < 2); simp only [b]; omega⟩
      rw [hX, hY, minPlus_bit_step X Y a b ha hb i j]
      have hCt : C t i j = minPlus X Y i j := ih' i j
      obtain ⟨⟨k₀, hk₀, hC₀⟩, hle⟩ := hstep t ht i j
      apply le_antisymm
      · -- `C (t+1)` is at most the minimum over witnesses
        obtain ⟨k₁, hk₁, hμ⟩ := exists_mem_eq_inf'
          (by obtain ⟨k, hk⟩ := exists_isWitness X Y i j; exact ⟨k, by simpa using hk⟩ :
            (univ.filter fun k => IsWitness X Y i j k).Nonempty) (fun k => a i k + b k j)
        rw [hμ, ← hCt]
        have hw : X i k₁ + Y k₁ j = minPlus X Y i j := by simpa using hk₁
        exact hle k₁ (by rw [hCt]; exact hw)
      · rw [hC₀, hCt]
        have hk₀w : k₀ ∈ univ.filter fun k => IsWitness X Y i j k := by
          simp only [mem_filter, mem_univ, true_and, IsWitness]; rw [← hCt]; exact hk₀
        have := inf'_le (fun k => a i k + b k j) hk₀w
        linarith
  intro i j
  have h := inv L le_rfl i j
  simpa using h

/-- Lemma 4.1: false sums of `H` bits are caught by at most `(H + 2) F` prime–index pairs (double counting). -/
theorem sum_card_prime_dvd_le {κ : Type*} (K : Finset κ) (v : κ → ℤ) (H : ℕ)
    (hv : ∀ k ∈ K, v k ≠ 0 ∧ (v k).natAbs < 3 * 2 ^ H) (P : Finset ℕ) (hP : ∀ r ∈ P, r.Prime) :
    ∑ r ∈ P, (K.filter fun k : κ => ((r : ℕ) : ℤ) ∣ v k).card ≤ (H + 2) * K.card := by
  classical
  have swap : ∑ r ∈ P, (K.filter fun k : κ => ((r : ℕ) : ℤ) ∣ v k).card =
      ∑ k ∈ K, (P.filter fun r : ℕ => (r : ℤ) ∣ v k).card := by
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [swap, mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro k hk
  obtain ⟨h0, hlt⟩ := hv k hk
  calc (P.filter fun r : ℕ => (r : ℤ) ∣ v k).card ≤ (v k).natAbs.primeFactors.card := by
        apply card_le_card
        intro r hr
        simp only [mem_filter] at hr
        rw [Nat.mem_primeFactors]
        exact ⟨hP r hr.1, Int.natCast_dvd.mp hr.2, Int.natAbs_ne_zero.mpr h0⟩
    _ ≤ H + 2 := card_primeFactors_le (v k) h0 H hlt

/-- Lemma 4.1: the stage recurrence `F_{j+1} ≤ c (1 + F_j / g_j)` gives `F_t ≤ c^t (t + F_0 / ∏ g_j)`. -/
theorem stage_bound_iter (F g : ℕ → ℝ) (c : ℝ) (hc : 1 ≤ c) (hg : ∀ j, 1 ≤ g j)
    (hF : ∀ j, F (j + 1) ≤ c * (1 + F j / g j)) :
    ∀ t : ℕ, F t ≤ c ^ t * (t + F 0 / ∏ j ∈ range t, g j) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hgt : 0 < g t := lt_of_lt_of_le one_pos (hg t)
    have hG : 0 < ∏ j ∈ range t, g j := prod_pos fun j _ => lt_of_lt_of_le one_pos (hg j)
    have hct : 1 ≤ c ^ t := one_le_pow₀ hc
    have hc0 : 0 < c := lt_of_lt_of_le one_pos hc
    set G := ∏ j ∈ range t, g j
    have h1 : F t / g t ≤ c ^ t * (t + F 0 / G) / g t := div_le_div_of_nonneg_right ih hgt.le
    have h2 : c ^ t * (t + F 0 / G) / g t = c ^ t * t / g t + c ^ t * (F 0 / (G * g t)) := by
      field_simp
    have h3 : c ^ t * t / g t ≤ c ^ t * t := by
      apply div_le_self (by positivity) (hg t)
    rw [prod_range_succ, pow_succ]
    push_cast
    calc F (t + 1) ≤ c * (1 + F t / g t) := hF t
      _ ≤ c * (1 + (c ^ t * t + c ^ t * (F 0 / (G * g t)))) := by
          apply mul_le_mul_of_nonneg_left _ hc0.le; linarith
      _ ≤ c * (c ^ t + (c ^ t * t + c ^ t * (F 0 / (G * g t)))) := by
          apply mul_le_mul_of_nonneg_left _ hc0.le; linarith
      _ = c ^ t * c * (t + 1 + F 0 / (G * g t)) := by ring

/-- Lemma 4.1: `π(2Q)(⌊log₂ 2Q⌋ + 1) + ⌊log₂(2Q+1)⌋ + 1 > 2Q`, the logarithm of `four_pow_le_primes`. -/
theorem primeCounting_lower (Q : ℕ) (hQ : 1 ≤ Q) :
    2 * Q < Nat.primeCounting (2 * Q) * (Nat.log 2 (2 * Q) + 1) + (Nat.log 2 (2 * Q + 1) + 1) := by
  have h := four_pow_le_primes Q hQ
  set π := Nat.primeCounting (2 * Q)
  set l1 := Nat.log 2 (2 * Q + 1)
  set l2 := Nat.log 2 (2 * Q)
  have a1 : 2 * Q + 1 < 2 ^ (l1 + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have a2 : 2 * Q < 2 ^ (l2 + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have b2 : (2 * Q) ^ π ≤ (2 ^ (l2 + 1)) ^ π := Nat.pow_le_pow_left a2.le _
  have : 2 ^ (2 * Q) < 2 ^ (π * (l2 + 1) + (l1 + 1)) := by
    calc 2 ^ (2 * Q) = 4 ^ Q := by rw [pow_mul]; norm_num
      _ ≤ (2 * Q + 1) * (2 * Q) ^ π := h
      _ < 2 ^ (l1 + 1) * (2 ^ (l2 + 1)) ^ π := by
          apply Nat.mul_lt_mul_of_lt_of_le a1 b2 (by positivity)
      _ = 2 ^ (π * (l2 + 1) + (l1 + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this

/-- Proposition 4.2: the least bit sum with a positive class count is the minimum over the witnesses. -/
theorem least_positive_class {κ : Type*} [Fintype κ] [DecidableEq κ] (W : Finset κ) (a b : κ → Fin 2)
    (hW : W.Nonempty) (cnt : Fin 2 → Fin 2 → ℕ)
    (hcnt : ∀ α β, cnt α β = (W.filter fun k => a k = α ∧ b k = β).card) :
    (∃ α β : Fin 2, 0 < cnt α β ∧ ∃ k ∈ W, a k = α ∧ b k = β ∧
        ((a k : ℕ) + b k = W.inf' hW fun k => (a k : ℕ) + b k)) ∧
      ∀ α β : Fin 2, 0 < cnt α β → (W.inf' hW fun k => (a k : ℕ) + b k) ≤ (α : ℕ) + β := by
  constructor
  · obtain ⟨k, hk, hmin⟩ := exists_mem_eq_inf' hW fun k => (a k : ℕ) + b k
    refine ⟨a k, b k, ?_, k, hk, rfl, rfl, hmin.symm⟩
    rw [hcnt, card_pos]; exact ⟨k, by simp [hk]⟩
  · intro α β h
    rw [hcnt, card_pos] at h
    obtain ⟨k, hk⟩ := h
    simp only [mem_filter] at hk
    obtain ⟨hkW, rfl, rfl⟩ := hk
    exact inf'_le _ hkW

end MinPlusLiu
