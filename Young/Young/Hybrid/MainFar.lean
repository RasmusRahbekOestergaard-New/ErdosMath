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

theorem norm_hOm_le (Q : ℝ) (k J₀ D : ℕ) (Yc : ℝ) (n : ℕ) : ‖hOm Q k J₀ D Yc n‖ ≤ J₀ + 2 := by
  unfold hOm
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ range (J₀ + 2), ‖if 4 * 2 ^ j / (k * Q) < ((n : ℕ) : ℝ) ∧
      ((n : ℕ) : ℝ) ≤ Yc then (omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ)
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
    {Y : ℝ} (hYc : ∀ g : ℕ, 1 ≤ g → (g : ℝ) < 4 * N₁ * N₂ * Lam → 4 * 2 ^ (J₀ g + 1) / (k * Q) ≤ Y / g)
    {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    α x * conj (α y) * Rfar w Q T Y k B J J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
        (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) =
      if Lam < |logRatio x y| then
        (if mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y < mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y then
          wGen B k (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (fun _ r c ↦ (if ((r * c : ℕ) : ℝ) ≤ Y / ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ) then 1 else 0) -
              hJ Q k J (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
                mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (r * c) -
              hOm Q k (J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2))
                (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
                  mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (Y / ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ)) (r * c))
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
      have hx1 : (x.1 : ℝ) < 2 * N₁ := (hbox x hax).2.1
      have hy2 : (y.2 : ℝ) < 2 * N₂ := (hbox y hay).2.2.2
      have hm1pos : 0 < m₁ := by omega
      have hm2pos : 0 < m₂ := by
        obtain ⟨hy1, -, -⟩ := mem_pairs hy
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
      have hlog : ((m₁ - m₂ : ℕ) : ℝ) / m₁ ≤ Real.log m₁ - Real.log m₂ := by
        have := Real.one_sub_inv_le_log_of_pos (div_pos hm1R hm2R)
        rw [Real.log_div hm1R.ne' hm2R.ne', inv_div] at this
        rw [Nat.cast_sub hm.le]
        calc ((m₁ : ℝ) - m₂) / m₁ = 1 - m₂ / m₁ := by field_simp
          _ ≤ _ := this
      have hLle : Real.log m₁ - Real.log m₂ ≤ Lam := by
        rw [← hL]; exact (le_abs_self _).trans (not_lt.1 hLamL)
      have hD1R : (1 : ℝ) ≤ ((m₁ - m₂ : ℕ) : ℝ) := by exact_mod_cast hD1
      have hGsmall : (G : ℝ) < 4 * N₁ * N₂ * Lam := by
        have h4 : 0 < 4 * N₁ * N₂ := by nlinarith
        have a : (G : ℝ) / (4 * N₁ * N₂) < 1 / m₁ := by
          rw [div_lt_div_iff₀ h4 hm1R]; linarith
        have b : 1 / (m₁ : ℝ) ≤ ((m₁ - m₂ : ℕ) : ℝ) / m₁ := by gcongr
        have c : (G : ℝ) / (4 * N₁ * N₂) < Lam := by linarith
        rwa [div_lt_iff₀ h4, mul_comm] at c
      by_cases hDJ : ((m₁ - m₂ : ℕ) : ℝ) ≤ 2 ^ (J₀ G)
      · rw [wGen_congr (h' := fun _ _ _ ↦ 0) fun d r c ↦ ?_, wGen_zero, mul_zero, mul_zero]
        rw [sub_eq_zero]
        exact hYc_sub_hJ hQ hk hD1 hDJ (hJ0 G) (hYc G hG hGsmall) (r * c)
      · exfalso
        push_neg at hDJ
        have hJ := hLam G hG
        have hLm : Lam * m₁ ≤ 2 ^ (J₀ G) := by
          have : Lam * m₁ * G ≤ 2 ^ (J₀ G) * G := by nlinarith
          exact le_of_mul_le_mul_right this (by linarith)
        have hlt : Lam < ((m₁ - m₂ : ℕ) : ℝ) / m₁ := by
          rw [lt_div_iff₀ hm1R]; linarith
        linarith
    · simp

/-- Size facts for a pair of pairs: `g ≤ N`, `m₁, m₂ ≤ N²`. -/
theorem pair_size {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ) ≤ N ∧
      (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y : ℝ) ≤ N ^ 2 ∧
      (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y : ℝ) ≤ N ^ 2 := by
  obtain ⟨h1, h2, hG⟩ := pair_facts hx hy
  obtain ⟨hx1, hx2, hxN⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, hyN⟩ := mem_pairs hy
  have hx1R : (1 : ℝ) ≤ x.1 := by exact_mod_cast hx1
  have hx2R : (1 : ℝ) ≤ x.2 := by exact_mod_cast hx2
  have hy1R : (1 : ℝ) ≤ y.1 := by exact_mod_cast hy1
  have hy2R : (1 : ℝ) ≤ y.2 := by exact_mod_cast hy2
  have hGle : Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 ≤ x.1 * x.2 :=
    Nat.mul_le_mul (Nat.gcd_le_left _ (by omega)) (Nat.gcd_le_left _ (by omega))
  have hGR : (1 : ℝ) ≤ ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ) := by exact_mod_cast hG
  have hx1N : (x.1 : ℝ) ≤ N := by nlinarith
  have hy2N : (y.2 : ℝ) ≤ N := by nlinarith
  have hy1N : (y.1 : ℝ) ≤ N := by nlinarith
  have hx2N : (x.2 : ℝ) ≤ N := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · calc ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ) ≤ ((x.1 * x.2 : ℕ) : ℝ) := by
          exact_mod_cast hGle
      _ ≤ N := by push_cast; exact hxN
  · have e : ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ) *
        (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y : ℝ) = (x.1 : ℝ) * y.2 := by
      exact_mod_cast h1.symm
    have hm0 : (0 : ℝ) ≤ (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have e : ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ) *
        (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y : ℝ) = (y.1 : ℝ) * x.2 := by
      exact_mod_cast h2.symm
    have hm0 : (0 : ℝ) ≤ (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Crude bound for the residue kernel `κ₀(c, K)` at `s = 1`. -/
theorem norm_kap0_le : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ c K : ℕ, c ≠ 0 → K ≠ 0 →
    ‖kap0 c K‖ ≤ K₀ * c * K := by
  obtain ⟨K₁, hK₁, h₁⟩ := norm_nuFac_le (ε := 1) one_pos
  obtain ⟨K₂, hK₂, h₂⟩ := norm_deltaFac_le (ε := 1) one_pos
  refine ⟨K₁ * K₂, by positivity, fun c K hc hK ↦ ?_⟩
  unfold kap0
  have hφ : ‖((c.totient : ℂ))⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]
    have : (1 : ℝ) ≤ c.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hc)
    exact inv_le_one_of_one_le₀ this
  have a := h₁ c hc 1 (by simp)
  have b := h₂ c K hK 1 (by simp)
  rw [Real.rpow_one] at a b
  rw [norm_mul, norm_mul]
  calc ‖((c.totient : ℂ))⁻¹‖ * (‖nuFac c 1‖ * ‖deltaFac c K 1‖)
      ≤ 1 * ((K₁ * c) * (K₂ * K)) := by gcongr
    _ = K₁ * K₂ * c * K := by ring

open scoped Classical in
/-- **The far part of the main difference.** -/
theorem exists_far_main_le (w : YWeight) (n : ℕ) :
    ∃ C K₀ : ℝ, 0 ≤ C ∧ 0 ≤ K₀ ∧ ∀ (N Q T Y Lam : ℝ) (k B J : ℕ) (J₀ : ℕ → ℕ) (α : ℕ × ℕ → ℂ)
      (N₁ N₂ : ℝ), 0 < Q → 0 < T → 0 < Lam → k ≠ 0 → 1 ≤ N → BoxSupp α N₁ N₂ →
      (∀ g, J₀ g ≤ J) → (∀ g, 1 ≤ g → 4 * N₁ * N₂ * Lam ≤ 2 ^ (J₀ g) * g) →
      (∀ g : ℕ, 1 ≤ g → (g : ℝ) < 4 * N₁ * N₂ * Lam → 4 * 2 ^ (J₀ g + 1) / (k * Q) ≤ Y / g) →
      ‖∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
          Rfar w Q T Y k B J J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)‖ ≤
        (N * (B * (#(allPrim B) * ((K₀ * B * (k * N ^ 5)) * (2 * J + 5))))) *
          (C * T / T ^ n / Lam ^ n) * (#(pairs N) * ∑ x ∈ pairs N, ‖α x‖ ^ 2) := by
  obtain ⟨C, hC, hfar⟩ := norm_sum_far_le w n
  obtain ⟨K₀, hK₀, hκ⟩ := norm_kap0_le
  refine ⟨C, K₀, hC, hK₀.le, fun N Q T Y Lam k B J J₀ α N₁ N₂ hQ hT hLam hk hN hbox hJ0 hLJ hYc ↦ ?_⟩
  set cF : ℕ × ℕ → ℕ × ℕ → ℂ := fun x y ↦
    if x ∈ pairs N ∧ y ∈ pairs N ∧
        mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y < mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y then
      wGen B k (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
        (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
        (fun _ r c ↦ (if ((r * c : ℕ) : ℝ) ≤ Y / ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ) then 1 else 0) -
          hJ Q k J (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
            mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (r * c) -
          hOm Q k (J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2))
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
              mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (Y / ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ)) (r * c))
    else 0 with hcF
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hKc : ∀ x y, ‖cF x y‖ ≤ N * (B * (#(allPrim B) * ((K₀ * B * (k * N ^ 5)) * (2 * J + 5)))) := by
    intro x y
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
    have hpos : 0 ≤ N * (B * (#(allPrim B) * ((K₀ * B * (k * N ^ 5)) * (2 * J + 5)))) := by
      positivity
    simp only [hcF]
    split_ifs with h
    · obtain ⟨hx, hy, hm⟩ := h
      obtain ⟨h1, h2, hG⟩ := pair_facts hx hy
      obtain ⟨sG, s1, s2⟩ := pair_size hx hy
      have hm1 : 0 < mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y := by omega
      have hm2 : 0 < mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y := by
        obtain ⟨hy1, -, -⟩ := mem_pairs hy
        obtain ⟨-, hx2, -⟩ := mem_pairs hx
        have : 0 < y.1 * x.2 := Nat.mul_pos hy1 hx2
        rw [h2] at this; exact Nat.pos_of_mul_pos_left this
      refine (norm_wGen_le (Kκ := K₀ * B * (k * N ^ 5)) (H := 2 * J + 5) ?_ ?_).trans ?_
      · intro c hc hcB
        have hK0 : k * (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) *
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y * mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            ≠ 0 := by positivity
        refine (hκ c _ (by omega) hK0).trans ?_
        have hcR : (c : ℝ) ≤ B := by exact_mod_cast hcB
        have hKR : ((k * (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) *
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y *
              mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) : ℕ) : ℝ) ≤ k * N ^ 5 := by
          push_cast
          have a : ((Nat.gcd x.1 y.1 : ℕ) : ℝ) * (Nat.gcd x.2 y.2 : ℕ) ≤ N := by
            have := sG; push_cast at this; exact this
          have hk0 : (0 : ℝ) ≤ k := by positivity
          calc (k : ℝ) * ((Nat.gcd x.1 y.1 : ℕ) * (Nat.gcd x.2 y.2 : ℕ)) *
                ((mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y : ℝ) *
                  (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y : ℝ))
              ≤ k * N * (N ^ 2 * N ^ 2) := by gcongr
            _ = k * N ^ 5 := by ring
        exact mul_le_mul (mul_le_mul_of_nonneg_left hcR hK₀.le) hKR (Nat.cast_nonneg _)
          (by positivity)
      · intro d r c
        set a := (if ((r * c : ℕ) : ℝ) ≤ Y / ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ) then (1 : ℂ)
          else 0)
        have e1 : ‖a‖ ≤ 1 := by simp only [a]; split_ifs <;> simp
        have e2 := norm_hJ_le Q k J (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
            mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (r * c)
        have e3 := norm_hOm_le Q k (J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2))
          (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
            mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
          (Y / ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ)) (r * c)
        have e4 : (J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) : ℝ) ≤ J := by exact_mod_cast hJ0 _
        have e5 := norm_sub_le (a - hJ Q k J (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
            mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (r * c))
          (hOm Q k (J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2))
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
              mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (Y / ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ)) (r * c))
        have e6 := norm_sub_le a (hJ Q k J (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
            mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (r * c))
        linarith
      · have hdiv : (#(Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2).divisors : ℝ) ≤ N :=
          (by exact_mod_cast Nat.card_divisors_le_self _ : (#(Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2).divisors : ℝ)
            ≤ ((Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 : ℕ) : ℝ)).trans sG
        have : 0 ≤ B * (#(allPrim B) * ((K₀ * B * (k * N ^ 5)) * (2 * J + 5))) := by positivity
        exact mul_le_mul_of_nonneg_right hdiv this
    · rw [norm_zero]; exact hpos
  have heq : ∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
      Rfar w Q T Y k B J J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
        (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) =
      ∑ x ∈ pairs N, ∑ y ∈ pairs N, if Lam < |logRatio x y| then
        cF x y * α x * conj (α y) * wHat w T (logRatio x y) else 0 := by
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    rw [far_term_eq w J₀ hQ hk hLam.le hbox hJ0 hLJ hYc hx hy]
    split_ifs with h1 h2
    · simp only [hcF, if_pos (And.intro hx (And.intro hy h2))]
    · simp only [hcF]
      rw [if_neg (show ¬(x ∈ pairs N ∧ y ∈ pairs N ∧ mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y <
        mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) from fun h ↦ h2 h.2.2)]
    · rfl
  rw [heq]
  exact hfar T Lam N _ α cF hT hLam hKc

end Young.Hybrid
