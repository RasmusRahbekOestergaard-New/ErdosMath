/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.MainReduce
import Young.Hybrid.SInftyCount
import Young.Hybrid.SInftyTrunc

/-!
# The far part of the main-term difference (blueprint, Section 5.5)

The far weight `R_far` vanishes unless `m₁ − m₂ > 2^{J₀(g)}`. With `α` supported in a dyadic box
and `2^{J₀(g)} g ≥ 4 N₁ N₂ Lam`, such pairs have `log(m₁/m₂) > Lam`, so `W` is tiny there.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid

open scoped Classical in
/-- **Crude bound for `𝒲[h]`.** -/
theorem norm_wGen_le {B k g m₁ m₂ : ℕ} {h : ℕ → ℕ → ℕ → ℂ} {Kκ H : ℝ}
    (hκ : ∀ c, 1 ≤ c → c ≤ B → ‖kap0 c (k * g * (m₁ * m₂))‖ ≤ Kκ) (hH : ∀ d r c, ‖h d r c‖ ≤ H) :
    ‖wGen B k g m₁ m₂ h‖ ≤ #g.divisors * (B * (#(allPrim B) * (Kκ * H))) := by
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 0 0)
  unfold wGen
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d _ ↦ ?_
  rw [norm_mul]
  have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  refine (mul_le_of_le_one_left (norm_nonneg _) hμ).trans ?_
  refine (norm_sum_le _ _).trans ?_
  have hB : (B : ℝ) = #(Icc 1 B) := by simp
  rw [hB, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun r _ ↦ ?_
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx ↦ ?_
  have hc := (mem_allPrim.1 hx).1
  have hKκ : 0 ≤ Kκ := (norm_nonneg _).trans (hκ x.1 hc.1 hc.2)
  split_ifs
  ·
    have h1 : ‖indC m₁ m₂ (d * k * r)‖ ≤ 1 := by unfold indC; split_ifs <;> simp
    have h2 : ‖x.2 m₁ * conj (x.2 m₂)‖ ≤ 1 := by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_one₀ (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
        (DirichletCharacter.norm_le_one _ _)
    rw [norm_mul, norm_mul, norm_mul]
    have h3 := hκ x.1 hc.1 hc.2
    have h4 := hH d r x.1
    calc ‖indC m₁ m₂ (d * k * r)‖ * ‖x.2 m₁ * conj (x.2 m₂)‖ * ‖kap0 x.1 (k * g * (m₁ * m₂))‖ *
          ‖h d r x.1‖ ≤ 1 * 1 * Kκ * H := by gcongr
      _ = Kκ * H := by ring
  · rw [norm_zero]
    exact mul_nonneg hKκ hH0

theorem wGen_zero (B k g m₁ m₂ : ℕ) : wGen B k g m₁ m₂ (fun _ _ _ ↦ 0) = 0 := by
  unfold wGen; simp

theorem norm_hJ_le (Q : ℝ) (k J D n : ℕ) : ‖hJ Q k J D n‖ ≤ J + 2 := by
  unfold hJ
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ range (J + 2), ‖if ((n : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
      (omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ) else 0‖ ≤ 1 := by
    intro j _
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_omega0_le _
    · simp
  refine (sum_le_sum this).trans ?_
  simp

theorem norm_hOm_le (Q : ℝ) (k J₀ D n : ℕ) : ‖hOm Q k J₀ D n‖ ≤ J₀ + 2 := by
  unfold hOm
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ range (J₀ + 2), ‖if 4 * 2 ^ j / (k * Q) < ((n : ℕ) : ℝ) ∧
      ((n : ℕ) : ℝ) ≤ 4 * 2 ^ (J₀ + 1) / (k * Q) then (omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ)
      else 0‖ ≤ 1 := by
    intro j _
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_omega0_le _
    · simp
  refine (sum_le_sum this).trans ?_
  simp

open scoped Classical in
/-- The far weight vanishes unless `log(m₁/m₂) > Lam`. -/
theorem far_term_eq (w : YWeight) {N Q T Lam : ℝ} {k B J : ℕ} (J₀ : ℕ → ℕ) {α : ℕ × ℕ → ℂ}
    {N₁ N₂ : ℝ} (hQ : 0 < Q) (hk : k ≠ 0) (hLam0 : 0 ≤ Lam) (hbox : BoxSupp α N₁ N₂)
    (hJ0 : ∀ g, J₀ g ≤ J) (hLam : ∀ g, 1 ≤ g → 4 * N₁ * N₂ * Lam ≤ 2 ^ (J₀ g) * g)
    {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    α x * conj (α y) * Rfar w Q T k B J J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
        (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) =
      if Lam < |logRatio x y| then
        (if mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y < mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y then
          wGen B k (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (fun _ r c ↦ (if ((r * c : ℕ) : ℝ) ≤ Ycut Q k J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) then 1 else 0) -
              hJ Q k J (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
                mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (r * c) -
              hOm Q k (J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2))
                (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
                  mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (r * c))
        else 0) * α x * conj (α y) * wHat w T (logRatio x y)
      else 0 := by
  obtain ⟨h1, h2, hG⟩ := pair_facts hx hy
  set G := Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 with hGd
  set m₁ := mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y with hm₁
  set m₂ := mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y with hm₂
  have hL : logRatio x y = Real.log m₁ - Real.log m₂ := (logRatio_eq_mOne_mTwo hx hy).symm
  by_cases hLamL : Lam < |logRatio x y|
  · rw [if_pos hLamL]
    unfold Rfar
    rw [← hL]
    split_ifs <;> ring
  · rw [if_neg hLamL]
    by_cases hax : α x = 0
    · simp [hax]
    by_cases hay : α y = 0
    · simp [hay]
    unfold Rfar
    split_ifs with hm
    · have hD1 : 1 ≤ m₁ - m₂ := by omega
      by_cases hDJ : ((m₁ - m₂ : ℕ) : ℝ) ≤ 2 ^ (J₀ G)
      · rw [wGen_congr (h' := fun _ _ _ ↦ 0) fun d r c ↦ ?_, wGen_zero, mul_zero, mul_zero]
        rw [sub_eq_zero]
        exact hYc_sub_hJ hQ hk hD1 hDJ (hJ0 G) (r * c)
      · exfalso
        apply hLamL
        push_neg at hDJ
        obtain ⟨bx1, -, -, -⟩ := hbox x hax
        obtain ⟨-, -, -, by2⟩ := hbox y hay
        have hx1 : (x.1 : ℝ) < 2 * N₁ := (hbox x hax).2.1
        have hy2 : (y.2 : ℝ) < 2 * N₂ := (hbox y hay).2.2.2
        have hm1pos : 0 < m₁ := by omega
        have hm2pos : 0 < m₂ := by
          obtain ⟨hy1, hx2, -⟩ := mem_pairs hy
          obtain ⟨-, hx2', -⟩ := mem_pairs hx
          have : 0 < y.1 * x.2 := Nat.mul_pos hy1 hx2'
          rw [h2] at this; exact Nat.pos_of_mul_pos_left this
        have hm1R : (0 : ℝ) < m₁ := by exact_mod_cast hm1pos
        have hm2R : (0 : ℝ) < m₂ := by exact_mod_cast hm2pos
        have hGR : (1 : ℝ) ≤ G := by exact_mod_cast hG
        have hprod : (m₁ : ℝ) * G < 4 * N₁ * N₂ := by
          have e : (x.1 : ℝ) * y.2 = G * m₁ := by exact_mod_cast h1
          have hx0 : (0 : ℝ) ≤ x.1 := Nat.cast_nonneg _
          have hy0 : (0 : ℝ) ≤ y.2 := Nat.cast_nonneg _
          nlinarith
        have hJ := hLam G hG
        have hLamm : Lam * m₁ ≤ 2 ^ (J₀ G) := by
          have : Lam * m₁ * G ≤ 2 ^ (J₀ G) * G := by nlinarith
          exact le_of_mul_le_mul_right this (by linarith)
        have hlog : ((m₁ - m₂ : ℕ) : ℝ) / m₁ ≤ Real.log m₁ - Real.log m₂ := by
          have := Real.one_sub_inv_le_log_of_pos (div_pos hm1R hm2R)
          rw [Real.log_div hm1R.ne' hm2R.ne', inv_div] at this
          rw [Nat.cast_sub hm.le]
          calc ((m₁ : ℝ) - m₂) / m₁ = 1 - m₂ / m₁ := by field_simp
            _ ≤ _ := this
        have hlt : Lam < ((m₁ - m₂ : ℕ) : ℝ) / m₁ := by
          rw [lt_div_iff₀ hm1R]; linarith
        rw [hL]
        exact lt_of_lt_of_le hlt (hlog.trans (le_abs_self _))
    · simp

end Young.Hybrid
