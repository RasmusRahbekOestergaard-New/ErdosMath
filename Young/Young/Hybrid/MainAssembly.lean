/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.MainOm

/-!
# The main-term difference (blueprint, Section 5.5)

`S^{(0)}_{≤Y} − (S^{(0)}_∞ + conj)` is split into its diagonal, the error sum `𝒟`, the sum
`S^{(0)}_{∞,2}` and the far part, each of which is bounded in the earlier files.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid

/-- The pair sum of a gcd-coordinate weight. -/
noncomputable def pairSumR (N : ℝ) (α : ℕ × ℕ → ℂ) (R : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
    R (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
      (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)

/-- Swapping `m₁, m₂` under conjugation conjugates the pair sum. -/
theorem pairSumR_swap (N : ℝ) (α : ℕ × ℕ → ℂ) (R : ℕ → ℕ → ℕ → ℂ) :
    pairSumR N α (fun g m₁ m₂ ↦ conj (R g m₂ m₁)) = conj (pairSumR N α R) := by
  unfold pairSumR
  rw [sum_comm]
  simp only [map_sum]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
  rw [Nat.gcd_comm y.1 x.1, Nat.gcd_comm y.2 x.2]
  have h1 : mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) y x =
      mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y := rfl
  have h2 : mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) y x =
      mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y := rfl
  rw [h1, h2]
  simp only [map_mul, Complex.conj_conj]
  ring

theorem pairSumR_add (N : ℝ) (α : ℕ × ℕ → ℂ) (R R' : ℕ → ℕ → ℕ → ℂ) :
    pairSumR N α (fun g m₁ m₂ ↦ R g m₁ m₂ + R' g m₁ m₂) = pairSumR N α R + pairSumR N α R' := by
  unfold pairSumR
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  ring

open scoped Classical in
/-- **The main-term difference, split.** -/
theorem norm_main_diff_le (w : YWeight) {N Q T Y : ℝ} {k B J : ℕ} (J₀ : ℕ → ℕ) (α : ℕ × ℕ → ℂ)
    (hα : ∀ x, ¬ Nat.Coprime (x.1 * x.2) k → α x = 0) (hk : k ≠ 0) (hY : Y ≤ 2 * Q)
    (hB : ⌊2 * Q⌋₊ ≤ B) (hNB : ⌊N⌋₊ * ⌊N⌋₊ ≤ B) :
    let Minf := ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y <
              mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y then
            α x * conj (α y) * wHat w T (logRatio x y) * aInf Q k B J x y
          else 0
    ‖(∑ u ∈ pairs N, ∑ v ∈ pairs N, α u * conj (α v) * wHat w T (logRatio u v) *
          aSmall Q Y k u v) - (Minf + conj Minf)‖ ≤
      ‖∑ x ∈ pairs N, α x * conj (α x) * wHat w T (logRatio x x) * aSmall Q Y k x x‖ +
        ‖∑ x ∈ pairs N, α x * conj (α x) *
          RD w T Y k B (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
            (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
            (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)‖ +
        ‖pairSumR N α (RD w T Y k B)‖ + 2 * ‖pairSumR N α (ROm w Q T Y k B J₀)‖ +
        2 * ‖pairSumR N α (Rfar w Q T Y k B J J₀)‖ := by
  intro Minf
  rw [main_diff_sum_eq w Q T N Y k B J α, offD_add_conj_eq w J₀ α hα hk hY hB hNB]
  have hsym : (∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
        (RD w T Y k B (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) +
          Rsym w Q T Y k B J J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y))) =
      pairSumR N α (RD w T Y k B) +
        ((pairSumR N α (ROm w Q T Y k B J₀) + pairSumR N α (Rfar w Q T Y k B J J₀)) +
          conj (pairSumR N α (ROm w Q T Y k B J₀) + pairSumR N α (Rfar w Q T Y k B J J₀))) := by
    rw [← pairSumR_add, ← pairSumR_swap, ← pairSumR_add, ← pairSumR_add]
    unfold pairSumR Rsym
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    simp only [map_add]
  rw [hsym]
  set a := ∑ x ∈ pairs N, α x * conj (α x) * wHat w T (logRatio x x) * aSmall Q Y k x x
  set b := ∑ x ∈ pairs N, α x * conj (α x) *
          RD w T Y k B (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
            (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
            (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
  set D := pairSumR N α (RD w T Y k B)
  set O := pairSumR N α (ROm w Q T Y k B J₀)
  set F := pairSumR N α (Rfar w Q T Y k B J J₀)
  have h1 : ‖a + (D + ((O + F) + conj (O + F)) - b)‖ ≤ ‖a‖ + ‖b‖ + ‖D‖ + 2 * ‖O‖ + 2 * ‖F‖ := by
    have e1 := norm_add_le a (D + ((O + F) + conj (O + F)) - b)
    have e2 := norm_sub_le (D + ((O + F) + conj (O + F))) b
    have e3 := norm_add_le D ((O + F) + conj (O + F))
    have e4 := norm_add_le (O + F) (conj (O + F))
    have e5 := norm_add_le O F
    rw [RCLike.norm_conj] at e4
    linarith
  exact h1

theorem norm_sq_mul_le {a b : ℂ} {M : ℝ} (h : ‖b‖ ≤ M) : ‖a * conj a * b‖ ≤ ‖a‖ ^ 2 * M := by
  rw [norm_mul, norm_mul, RCLike.norm_conj, ← sq]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The two diagonal terms of the main-term difference. -/
theorem exists_main_diag_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T Bw : ℝ), 0 < T → (∀ x, w.w x ≤ Bw) →
    ∀ (Q Y : ℝ) (k B : ℕ) (N : ℝ) (α : ℕ × ℕ → ℂ), k ≠ 0 → 1 ≤ Y → 1 ≤ N →
    ‖∑ x ∈ pairs N, α x * conj (α x) * wHat w T (logRatio x x) * aSmall Q Y k x x‖ +
        ‖∑ x ∈ pairs N, α x * conj (α x) *
          RD w T Y k B (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
            (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
            (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)‖ ≤
      C * Bw * T * Y ^ (1 + 2 * ε) * ((k : ℝ) * N) ^ ε * (((k : ℝ) * N) ^ 2) ^ ε *
        ∑ x ∈ pairs N, ‖α x‖ ^ 2 := by
  obtain ⟨C₁, hC₁, ha⟩ := norm_aSmall_self_le hε hε1
  obtain ⟨C₂, hC₂, hw⟩ := norm_wGen_hDw_le hε hε1
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow hε
  refine ⟨4 * (C₁ + Cd * (2 * C₂)), by positivity, ?_⟩
  intro w T Bw hT hB Q Y k B N α hk hY hN
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  have hKN : (1 : ℝ) ≤ k * N := one_le_mul_of_one_le_of_one_le hk1 hN
  set P : ℝ := ((k : ℝ) * N) ^ ε
  set P2 : ℝ := (((k : ℝ) * N) ^ 2) ^ ε
  have hP : 1 ≤ P := Real.one_le_rpow hKN hε.le
  have hP2 : 1 ≤ P2 := Real.one_le_rpow (by nlinarith) hε.le
  have hPP : P * P = P2 := by
    show ((k : ℝ) * N) ^ ε * ((k : ℝ) * N) ^ ε = (((k : ℝ) * N) ^ 2) ^ ε
    rw [sq, ← Real.mul_rpow (by positivity) (by positivity)]
  have hWh : ∀ L, ‖wHat w T L‖ ≤ 4 * Bw * T := fun L ↦
    (norm_wHat_le w T L).trans (integral_w_abs_div_le w hT hB)
  have hYp : 0 ≤ Y ^ (1 + 2 * ε) := by positivity
  -- size facts on the pairs
  have hsz : ∀ x ∈ pairs N, x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ ((x.1 * x.2 : ℕ) : ℝ) ≤ N := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := mem_pairs hx
    refine ⟨by omega, by omega, by push_cast; exact h3⟩
  have hgN : ∀ x ∈ pairs N, ((k * (x.1 * x.2) : ℕ) : ℝ) ≤ k * N := by
    intro x hx
    push_cast
    have := (hsz x hx).2.2; push_cast at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hA : ∀ x ∈ pairs N, ‖wHat w T (logRatio x x) * aSmall Q Y k x x‖ ≤
      4 * Bw * T * (C₁ * Y ^ (1 + 2 * ε) * P * P2) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hsz x hx
    rw [norm_mul]
    refine mul_le_mul (hWh _) ((ha Q Y k x hk hY h1 h2).trans ?_) (norm_nonneg _) (by positivity)
    have e1 : (k : ℝ) ^ ε ≤ P := Real.rpow_le_rpow (by positivity) (by nlinarith) hε.le
    have e2 : ((k * (x.1 * x.2 * x.1 * x.2) : ℕ) : ℝ) ^ ε ≤ P2 := by
      refine Real.rpow_le_rpow (by positivity) ?_ hε.le
      have := hgN x hx
      have h0 : (0 : ℝ) ≤ ((k * (x.1 * x.2) : ℕ) : ℝ) := by positivity
      calc ((k * (x.1 * x.2 * x.1 * x.2) : ℕ) : ℝ) ≤ ((k * (x.1 * x.2) : ℕ) : ℝ) ^ 2 := by
            push_cast; nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
              (Nat.cast_nonneg (α := ℝ) (x.1 * x.2))) (sub_nonneg.2 hk1),
              mul_nonneg (Nat.cast_nonneg (α := ℝ) x.1) (Nat.cast_nonneg (α := ℝ) x.2)]
        _ ≤ ((k : ℝ) * N) ^ 2 := pow_le_pow_left₀ h0 this 2
    have hC1Y : 0 ≤ C₁ * Y ^ (1 + 2 * ε) := by positivity
    calc C₁ * Y ^ (1 + 2 * ε) * (k : ℝ) ^ ε * ((k * (x.1 * x.2 * x.1 * x.2) : ℕ) : ℝ) ^ ε
        ≤ C₁ * Y ^ (1 + 2 * ε) * P * ((k * (x.1 * x.2 * x.1 * x.2) : ℕ) : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hC1Y) (by positivity)
      _ ≤ C₁ * Y ^ (1 + 2 * ε) * P * P2 :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
  have hD : ∀ x ∈ pairs N, ‖RD w T Y k B (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
            (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
            (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)‖ ≤
      4 * Bw * T * (Cd * (2 * C₂) * Y ^ (1 + 2 * ε) * P * P2) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hsz x hx
    have hm1 : mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x = 1 := by
      simp [mOne, Nat.gcd_self, Nat.div_self (Nat.pos_of_ne_zero h1),
        Nat.div_self (Nat.pos_of_ne_zero h2)]
    have hm2 : mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x = 1 := by
      simp [mTwo, Nat.gcd_self, Nat.div_self (Nat.pos_of_ne_zero h1),
        Nat.div_self (Nat.pos_of_ne_zero h2)]
    rw [hm1, hm2, Nat.gcd_self, Nat.gcd_self]
    unfold RD
    rw [norm_mul]
    have hg : x.1 * x.2 ≠ 0 := mul_ne_zero h1 h2
    have hW := hw Y k B (x.1 * x.2) 1 1 hk hg (by simp [hk, hg]) hY
    refine mul_le_mul (hWh _) (hW.trans ?_) (norm_nonneg _) (by positivity)
    have hkg := hgN x hx
    have e0 : ((x.1 * x.2 : ℕ) : ℝ) ^ ε ≤ P := by
      refine Real.rpow_le_rpow (by positivity) ?_ hε.le
      have := h3
      nlinarith [Nat.cast_nonneg (α := ℝ) (x.1 * x.2)]
    have e1 : ((k * (x.1 * x.2) : ℕ) : ℝ) ^ ε ≤ P :=
      Real.rpow_le_rpow (by positivity) hkg hε.le
    have e2 : ((k * (x.1 * x.2) * (1 * 1) : ℕ) : ℝ) ^ ε ≤ P := by
      rw [mul_one, mul_one]; exact e1
    have hdv : (#(x.1 * x.2).divisors : ℝ) ≤ Cd * P :=
      (hdiv _ hg).trans (mul_le_mul_of_nonneg_left e0 (by linarith))
    have hC2Y : 0 ≤ C₂ * Y ^ (1 + 2 * ε) := by positivity
    calc (#(x.1 * x.2).divisors : ℝ) * (2 * (C₂ * Y ^ (1 + 2 * ε) *
          ((k * (x.1 * x.2) : ℕ) : ℝ) ^ ε * ((k * (x.1 * x.2) * (1 * 1) : ℕ) : ℝ) ^ ε))
        ≤ (Cd * P) * (2 * (C₂ * Y ^ (1 + 2 * ε) * P * P)) := by
          refine mul_le_mul hdv ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_left e1 hC2Y) e2 (by positivity)
            (by positivity)
      _ = Cd * (2 * C₂) * Y ^ (1 + 2 * ε) * P * (P * P) := by ring
      _ = Cd * (2 * C₂) * Y ^ (1 + 2 * ε) * P * P2 := by
          rw [hPP]
  have e1 := norm_sum_le (pairs N) fun x ↦
    α x * conj (α x) * wHat w T (logRatio x x) * aSmall Q Y k x x
  have e2 := norm_sum_le (pairs N) fun x ↦ α x * conj (α x) *
          RD w T Y k B (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
            (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
            (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
  have s1 : ∑ x ∈ pairs N, ‖α x * conj (α x) * wHat w T (logRatio x x) * aSmall Q Y k x x‖ ≤
      ∑ x ∈ pairs N, ‖α x‖ ^ 2 * (4 * Bw * T * (C₁ * Y ^ (1 + 2 * ε) * P * P2)) :=
    sum_le_sum fun x hx ↦ by rw [mul_assoc]; exact norm_sq_mul_le (hA x hx)
  have s2 : ∑ x ∈ pairs N, ‖α x * conj (α x) *
          RD w T Y k B (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
            (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
            (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)‖ ≤
      ∑ x ∈ pairs N, ‖α x‖ ^ 2 * (4 * Bw * T * (Cd * (2 * C₂) * Y ^ (1 + 2 * ε) * P * P2)) :=
    sum_le_sum fun x hx ↦ norm_sq_mul_le (hD x hx)
  rw [← sum_mul] at s1 s2
  have : ∀ S : ℝ, S * (4 * Bw * T * (C₁ * Y ^ (1 + 2 * ε) * P * P2)) +
      S * (4 * Bw * T * (Cd * (2 * C₂) * Y ^ (1 + 2 * ε) * P * P2)) =
      4 * (C₁ + Cd * (2 * C₂)) * Bw * T * Y ^ (1 + 2 * ε) * P * P2 * S := fun S ↦ by ring
  rw [← this]
  linarith

end Young.Hybrid
