/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.MonoQ
import Young.Hybrid.PrimeBlock

/-!
# Iterating Lemmas 2.1 and 2.2

With the primes of `(P, 8P]` not dividing `k` (`primeBlock`), `m` applications of Lemma 2.1
(resp. 2.2) give `Δ(Q, k, T, N) ≤ 4^m sup Δ(Q, k, T, N')` over `N' ∈ [N P^m, N (8P)^m]`
(resp. `Δ(Q, k, T, N) ≤ 4^m sup Δ(Q', k, T, N)` over `Q' ∈ [Q P^m, Q (8P)^m]`), provided
`P ≥ 2^20` is large compared with `log k`, `log Q` and `log N` (`youngBound_iterate_N`,
`youngBound_iterate_Q`).
-/

open Finset

namespace Young.Hybrid

variable {Θ : ThetaSel}

theorem primeBlock_facts {P : ℝ} (hP : 2 ^ 20 ≤ P) {k : ℕ} (hk : 1 ≤ k) {L : ℝ}
    (hL : 2 * L + 1 ≤ (P - Real.log k) / 2) (hL0 : 0 ≤ L) :
    (primeBlock P k).Nonempty ∧ 2 * L ≤ (primeBlock P k).card * Real.log P := by
  have h := card_primeBlock_mul_log_ge hP hk
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  refine ⟨?_, by linarith⟩
  rw [← card_pos]
  by_contra h0
  push Not at h0
  have : (primeBlock P k).card = 0 := by omega
  rw [this] at h
  simp at h
  linarith

/-- `m` applications of Lemma 2.1. -/
theorem youngBound_iterate_N {Q T P D : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hP : 2 ^ 20 ≤ P) (hD : 0 ≤ D) (m : ℕ) :
    ∀ N : ℝ, 1 ≤ N →
      2 * (Real.log Q + 2 * Real.log (N * (8 * P) ^ m)) + 1 ≤ (P - Real.log k) / 2 →
      (∀ N', N * P ^ m ≤ N' → N' ≤ N * (8 * P) ^ m → YoungBound Θ Q k T N' D) →
      YoungBound Θ Q k T N (4 ^ m * D) := by
  have hP0 : 0 < P := by linarith
  have hP1 : 1 < P := by linarith
  induction m with
  | zero =>
    intro N hN _ h
    simpa using h N (by simp) (by simp)
  | succ m ih =>
    intro N hN hcard h
    have hlogQ := Real.log_nonneg hQ
    have hpow : 1 ≤ (8 * P) ^ m := one_le_pow₀ (by linarith)
    have hlogN : Real.log N ≤ Real.log (N * (8 * P) ^ (m + 1)) :=
      Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith)
        (one_le_pow₀ (by linarith)))
    have hlogN0 := Real.log_nonneg hN
    obtain ⟨hne, hc⟩ := primeBlock_facts hP hk (L := Real.log Q + 2 * Real.log N)
      (by linarith) (by linarith)
    rw [pow_succ', mul_assoc]
    refine youngBound_of_mul_prime hQ hk hT hN hP1 (primeBlock P k) hne
      (fun p hp ↦ (mem_primeBlock hP0.le hp).1) (fun p hp ↦ (mem_primeBlock hP0.le hp).2.1)
      (fun p hp ↦ (mem_primeBlock hP0.le hp).2.2.1.le) (by linarith) (by positivity)
      fun p hp ↦ ?_
    obtain ⟨-, -, hPp, hp8⟩ := mem_primeBlock hP0.le hp
    have hp1 : (1 : ℝ) ≤ p := by linarith
    refine ih (N * p) (by nlinarith) ?_ fun N' h1 h2 ↦ h N' ?_ ?_
    · refine le_trans ?_ hcard
      have : Real.log (N * p * (8 * P) ^ m) ≤ Real.log (N * (8 * P) ^ (m + 1)) := by
        refine Real.log_le_log (by positivity) ?_
        rw [pow_succ]
        have := mul_le_mul_of_nonneg_left hp8 (by linarith : 0 ≤ N)
        nlinarith [pow_pos (by linarith : (0 : ℝ) < 8 * P) m]
      linarith
    · refine le_trans ?_ h1
      rw [pow_succ]
      have : N * P ≤ N * p := mul_le_mul_of_nonneg_left hPp.le (by linarith)
      nlinarith [pow_pos hP0 m]
    · refine h2.trans ?_
      rw [pow_succ]
      have : N * p ≤ N * (8 * P) := mul_le_mul_of_nonneg_left hp8 (by linarith)
      nlinarith [pow_pos (by linarith : (0 : ℝ) < 8 * P) m]

/-- `m` applications of Lemma 2.2. -/
theorem youngBound_iterate_Q {T N P D : ℝ} {k : ℕ} (hk : 1 ≤ k) (hT : 1 ≤ T) (hN : 1 ≤ N)
    (hP : 2 ^ 20 ≤ P) (hD : 0 ≤ D) (m : ℕ) :
    ∀ Q : ℝ, 1 ≤ Q →
      2 * (Real.log N + 2 * Real.log (Q * (8 * P) ^ m)) + 1 ≤ (P - Real.log k) / 2 →
      (∀ Q', Q * P ^ m ≤ Q' → Q' ≤ Q * (8 * P) ^ m → YoungBound Θ Q' k T N D) →
      YoungBound Θ Q k T N (4 ^ m * D) := by
  have hP0 : 0 < P := by linarith
  have hP2 : 2 < P := by linarith
  induction m with
  | zero =>
    intro Q hQ _ h
    simpa using h Q (by simp) (by simp)
  | succ m ih =>
    intro Q hQ hcard h
    have hlogN := Real.log_nonneg hN
    have hlogQ : Real.log Q ≤ Real.log (Q * (8 * P) ^ (m + 1)) :=
      Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith)
        (one_le_pow₀ (by linarith)))
    have hlogQ0 := Real.log_nonneg hQ
    obtain ⟨hne, hc⟩ := primeBlock_facts hP hk (L := Real.log N + 2 * Real.log Q)
      (by linarith) (by linarith)
    rw [pow_succ', mul_assoc]
    refine youngBound_of_mul_prime_Q hQ hk hT hN hP2 (primeBlock P k) hne
      (fun p hp ↦ (mem_primeBlock hP0.le hp).1) (fun p hp ↦ (mem_primeBlock hP0.le hp).2.1)
      (fun p hp ↦ (mem_primeBlock hP0.le hp).2.2.1.le) (by linarith) (by positivity)
      fun p hp ↦ ?_
    obtain ⟨-, -, hPp, hp8⟩ := mem_primeBlock hP0.le hp
    have hp1 : (1 : ℝ) ≤ p := by linarith
    refine ih (Q * p) (by nlinarith) ?_ fun Q' h1 h2 ↦ h Q' ?_ ?_
    · refine le_trans ?_ hcard
      have : Real.log (Q * p * (8 * P) ^ m) ≤ Real.log (Q * (8 * P) ^ (m + 1)) := by
        refine Real.log_le_log (by positivity) ?_
        rw [pow_succ]
        have := mul_le_mul_of_nonneg_left hp8 (by linarith : 0 ≤ Q)
        nlinarith [pow_pos (by linarith : (0 : ℝ) < 8 * P) m]
      linarith
    · refine le_trans ?_ h1
      rw [pow_succ]
      have : Q * P ≤ Q * p := mul_le_mul_of_nonneg_left hPp.le (by linarith)
      nlinarith [pow_pos hP0 m]
    · refine h2.trans ?_
      rw [pow_succ]
      have : Q * p ≤ Q * (8 * P) := mul_le_mul_of_nonneg_left hp8 (by linarith)
      nlinarith [pow_pos (by linarith : (0 : ℝ) < 8 * P) m]

end Young.Hybrid
