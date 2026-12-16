/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.MainFar
import Young.Hybrid.SInftyTotal
import Young.Hybrid.CharDecomp

/-!
# The diagonal terms of the main-term difference (blueprint, Section 5.5)

`Σ_{r ∣ m^∞} Σ_{χ, c r ≤ Y} |κ₀(c, K)| ≪_ε Y^{1+2ε} m^ε K^ε`, which bounds both diagonals.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid

open scoped Classical in
theorem card_prim_le (j : ℕ) [NeZero j] :
    (#((univ : Finset (DirichletCharacter ℂ j)).filter (·.IsPrimitive)) : ℝ) ≤ j.totient := by
  have := card_filter_le (univ : Finset (DirichletCharacter ℂ j)) (·.IsPrimitive)
  rw [card_univ, card_dirichletCharacter] at this
  exact_mod_cast this

open scoped Classical in
/-- **The basic diagonal count.** -/
theorem sum_kap0_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B m K : ℕ) (Y : ℝ), m ≠ 0 → K ≠ 0 → 1 ≤ Y →
      ∑ r ∈ Icc 1 B, ∑ x ∈ allPrim B,
        (if (∀ p, p.Prime → p ∣ r → p ∣ m) ∧ ((x.1 * r : ℕ) : ℝ) ≤ Y then ‖kap0 x.1 K‖ else 0) ≤
        C * Y ^ (1 + 2 * ε) * (m : ℝ) ^ ε * (K : ℝ) ^ ε := by
  obtain ⟨K₁, hK₁, h₁⟩ := norm_nuFac_le hε
  obtain ⟨K₂, hK₂, h₂⟩ := norm_deltaFac_le hε
  obtain ⟨Cs, hCs, hs⟩ := card_smooth_filter_le hε
  refine ⟨Cs * (K₁ * K₂), by positivity, fun B m K Y hm hK hY ↦ ?_⟩
  have hY0 : 0 < Y := by linarith
  set M := Y * (K₁ * K₂ * Y ^ ε * (K : ℝ) ^ ε) with hM
  have hM0 : 0 ≤ M := by positivity
  -- the bound for one character
  have hone : ∀ x ∈ allPrim B, ((x.1 : ℕ) : ℝ) ≤ Y →
      ‖kap0 x.1 K‖ ≤ (x.1.totient : ℝ)⁻¹ * (K₁ * K₂ * Y ^ ε * (K : ℝ) ^ ε) := by
    intro x hx hxY
    have hc := (mem_allPrim.1 hx).1
    have hc0 : x.1 ≠ 0 := by omega
    unfold kap0
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have a := h₁ x.1 hc0 1 (by simpa using hε1)
    have b := h₂ x.1 K hK 1 (by simpa using hε1)
    have hcY : ((x.1 : ℕ) : ℝ) ^ ε ≤ Y ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) hxY hε.le
    have hφ : (0 : ℝ) ≤ (x.1.totient : ℝ)⁻¹ := by positivity
    calc (x.1.totient : ℝ)⁻¹ * (‖nuFac x.1 1‖ * ‖deltaFac x.1 K 1‖)
        ≤ (x.1.totient : ℝ)⁻¹ * ((K₁ * Y ^ ε) * (K₂ * (K : ℝ) ^ ε)) := by
          gcongr
          · exact a.trans (by gcongr)
      _ = _ := by ring
  have hinner : ∀ r ∈ Icc 1 B, ∑ x ∈ allPrim B,
      (if (∀ p, p.Prime → p ∣ r → p ∣ m) ∧ ((x.1 * r : ℕ) : ℝ) ≤ Y then ‖kap0 x.1 K‖ else 0) ≤
      if (∀ p, p.Prime → p ∣ r → p ∣ m) ∧ (r : ℝ) ≤ Y then M else 0 := by
    intro r hr
    have hr1 : 1 ≤ r := (mem_Icc.1 hr).1
    have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    by_cases hc : (∀ p, p.Prime → p ∣ r → p ∣ m) ∧ (r : ℝ) ≤ Y
    · rw [if_pos hc]
      have step1 : ∑ x ∈ allPrim B,
          (if (∀ p, p.Prime → p ∣ r → p ∣ m) ∧ ((x.1 * r : ℕ) : ℝ) ≤ Y then ‖kap0 x.1 K‖ else 0) ≤
          ∑ x ∈ allPrim B, (if ((x.1 : ℕ) : ℝ) ≤ Y then
            (x.1.totient : ℝ)⁻¹ * (K₁ * K₂ * Y ^ ε * (K : ℝ) ^ ε) else 0) := by
        refine sum_le_sum fun x hx ↦ ?_
        split_ifs with h1 h2
        · exact hone x hx h2
        · exfalso; apply h2
          have := h1.2; push_cast at this
          have hc1 : (0 : ℝ) ≤ x.1 := Nat.cast_nonneg _
          nlinarith
        · positivity
        · exact le_rfl
      refine step1.trans ?_
      unfold allPrim
      rw [sum_sigma]
      have step2 : ∀ j ∈ Icc 1 B, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ j)).filter (·.IsPrimitive),
          (if ((j : ℕ) : ℝ) ≤ Y then (j.totient : ℝ)⁻¹ * (K₁ * K₂ * Y ^ ε * (K : ℝ) ^ ε) else 0) ≤
          if ((j : ℕ) : ℝ) ≤ Y then K₁ * K₂ * Y ^ ε * (K : ℝ) ^ ε else 0 := by
        intro j hj
        have hj0 : j ≠ 0 := by have := (mem_Icc.1 hj).1; omega
        have : NeZero j := ⟨hj0⟩
        rw [sum_const, nsmul_eq_mul]
        split_ifs
        · have hφ : (0 : ℝ) < j.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hj0)
          calc (#((univ : Finset (DirichletCharacter ℂ j)).filter (·.IsPrimitive)) : ℝ) *
                ((j.totient : ℝ)⁻¹ * (K₁ * K₂ * Y ^ ε * (K : ℝ) ^ ε))
              ≤ (j.totient : ℝ) * ((j.totient : ℝ)⁻¹ * (K₁ * K₂ * Y ^ ε * (K : ℝ) ^ ε)) := by
                gcongr; exact_mod_cast card_prim_le j
            _ = _ := by field_simp
        · simp
      refine (sum_le_sum step2).trans ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, hM]
      gcongr
      have hsub : (Icc 1 B).filter (fun j ↦ ((j : ℕ) : ℝ) ≤ Y) ⊆ Icc 1 ⌊Y⌋₊ := by
        intro j hj
        rw [mem_filter, mem_Icc] at hj
        rw [mem_Icc]
        exact ⟨hj.1.1, Nat.le_floor hj.2⟩
      calc (#((Icc 1 B).filter (fun j ↦ ((j : ℕ) : ℝ) ≤ Y)) : ℝ) ≤ #(Icc 1 ⌊Y⌋₊) := by
            exact_mod_cast card_le_card hsub
        _ ≤ Y := by rw [Nat.card_Icc]; simp only [add_tsub_cancel_right]; exact Nat.floor_le hY0.le
    · rw [if_neg hc]
      refine le_of_eq (sum_eq_zero fun x hx ↦ ?_)
      rw [if_neg]
      intro h
      apply hc
      refine ⟨h.1, ?_⟩
      have := h.2; push_cast at this
      have hc1 : (1 : ℝ) ≤ x.1 := by exact_mod_cast (mem_allPrim.1 hx).1.1
      nlinarith
  refine (sum_le_sum hinner).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hY1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hY)
  have hsub : (Icc 1 B).filter (fun r ↦ (∀ p, p.Prime → p ∣ r → p ∣ m) ∧ (r : ℝ) ≤ Y) ⊆
      (Icc 1 ⌊Y⌋₊).filter (fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ m) := by
    intro r hr
    rw [mem_filter, mem_Icc] at hr
    rw [mem_filter, mem_Icc]
    exact ⟨⟨hr.1.1, Nat.le_floor hr.2.2⟩, hr.2.1⟩
  have hcard := (card_le_card hsub)
  have h3 := hs m ⌊Y⌋₊ hm hY1
  have hfl : ((⌊Y⌋₊ : ℕ) : ℝ) ^ ε ≤ Y ^ ε :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hY0.le) hε.le
  have hYe : Y ^ (1 + 2 * ε) = Y * Y ^ ε * Y ^ ε := by
    rw [Real.rpow_add hY0, Real.rpow_one, two_mul, Real.rpow_add hY0]; ring
  calc (#((Icc 1 B).filter (fun r ↦ (∀ p, p.Prime → p ∣ r → p ∣ m) ∧ (r : ℝ) ≤ Y)) : ℝ) * M
      ≤ (Cs * Y ^ ε * (m : ℝ) ^ ε) * M := by
        gcongr
        calc _ ≤ (#((Icc 1 ⌊Y⌋₊).filter (fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ m)) : ℝ) := by
              exact_mod_cast hcard
          _ ≤ Cs * ((⌊Y⌋₊ : ℕ) : ℝ) ^ ε * (m : ℝ) ^ ε := h3
          _ ≤ Cs * Y ^ ε * (m : ℝ) ^ ε := by gcongr
    _ = _ := by rw [hM, hYe]; ring

open scoped Classical in
/-- **The diagonal of `S^{(0)}_{≤Y}`**, per pair. -/
theorem norm_aSmall_self_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q Y : ℝ) (k : ℕ) (x : ℕ × ℕ), k ≠ 0 → 1 ≤ Y → x.1 ≠ 0 → x.2 ≠ 0 →
      ‖aSmall Q Y k x x‖ ≤
        C * Y ^ (1 + 2 * ε) * (k : ℝ) ^ ε * ((k * (x.1 * x.2 * x.1 * x.2) : ℕ) : ℝ) ^ ε := by
  obtain ⟨C, hC, h⟩ := sum_kap0_le hε hε1
  refine ⟨C, hC, fun Q Y k x hk hY hx1 hx2 ↦ ?_⟩
  have hK : k * (x.1 * x.2 * x.1 * x.2) ≠ 0 := by positivity
  refine le_trans ?_ (h ⌊2 * Q⌋₊ k _ Y hk hK hY)
  unfold aSmall moduliW
  refine (norm_sum_le _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun χ _ ↦ (norm_sum_le _ _).trans (sum_le_sum fun r _ ↦ ?_)
  split_ifs with h1 h2
  · have hc : ‖(χ.2 x.1 * conj (χ.2 x.2)) * conj (χ.2 x.1 * conj (χ.2 x.2))‖ ≤ 1 := by
      rw [norm_mul, RCLike.norm_conj, norm_mul, RCLike.norm_conj]
      have a := DirichletCharacter.norm_le_one χ.2 x.1
      have b := DirichletCharacter.norm_le_one χ.2 x.2
      have a0 := norm_nonneg (χ.2 x.1)
      have b0 := norm_nonneg (χ.2 x.2)
      calc ‖χ.2 x.1‖ * ‖χ.2 x.2‖ * (‖χ.2 x.1‖ * ‖χ.2 x.2‖) ≤ 1 * 1 * (1 * 1) := by gcongr
        _ = 1 := by ring
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hc
  · exact absurd ⟨h1.2.2.2, h1.1⟩ h2
  · rw [norm_zero]; exact norm_nonneg _
  · rw [norm_zero]

open scoped Classical in
/-- **Crude bound for the `𝒟` weight**, used on the diagonal. -/
theorem norm_wGen_hDw_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : ℝ) (k B : ℕ) (g m₁ m₂ : ℕ), k ≠ 0 → g ≠ 0 →
      k * g * (m₁ * m₂) ≠ 0 → 1 ≤ Y →
      ‖wGen B k g m₁ m₂ (hDw Y g)‖ ≤
        #g.divisors * (2 * (C * Y ^ (1 + 2 * ε) * ((k * g : ℕ) : ℝ) ^ ε *
          ((k * g * (m₁ * m₂) : ℕ) : ℝ) ^ ε)) := by
  obtain ⟨C, hC, h⟩ := sum_kap0_le hε hε1
  refine ⟨C, hC, fun Y k B g m₁ m₂ hk hg hK hY ↦ ?_⟩
  have hYc : Y / (g : ℝ) ≤ Y :=
    div_le_self (by linarith) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hg)
  have hkg : k * g ≠ 0 := mul_ne_zero hk hg
  have hS := h B (k * g) (k * g * (m₁ * m₂)) Y hkg hK hY
  unfold wGen
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd ↦ ?_
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  rw [norm_mul]
  have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  refine (mul_le_of_le_one_left (norm_nonneg _) hμ).trans ?_
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun r _ ↦ (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  have hc1 : 1 ≤ x.1 := (mem_allPrim.1 hx).1.1
  split_ifs with h1 h2
  · have e1 : ‖indC m₁ m₂ (d * k * r)‖ ≤ 1 := by unfold indC; split_ifs <;> simp
    have e2 : ‖x.2 m₁ * conj (x.2 m₂)‖ ≤ 1 := by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_one₀ (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
        (DirichletCharacter.norm_le_one _ _)
    have e3 : ‖hDw Y g d r x.1‖ ≤ 2 := by
      unfold hDw
      refine (norm_sub_le _ _).trans ?_
      have a : ‖(if ((x.1 * (d * r) : ℕ) : ℝ) ≤ Y then (1 : ℂ) else 0)‖ ≤ 1 := by
        split_ifs <;> simp
      have b : ‖(if ((r * x.1 : ℕ) : ℝ) ≤ Y / g then (1 : ℂ) else 0)‖ ≤ 1 := by
        split_ifs <;> simp
      linarith
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖indC m₁ m₂ (d * k * r)‖ * ‖x.2 m₁ * conj (x.2 m₂)‖ * ‖kap0 x.1 (k * g * (m₁ * m₂))‖ *
          ‖hDw Y g d r x.1‖ ≤ 1 * 1 * ‖kap0 x.1 (k * g * (m₁ * m₂))‖ * 2 := by gcongr
      _ = 2 * ‖kap0 x.1 (k * g * (m₁ * m₂))‖ := by ring
  · -- `c r > Y`: the weight vanishes
    have hlt : Y < ((x.1 * r : ℕ) : ℝ) := not_le.1 fun h' ↦ h2 ⟨h1.1, h'⟩
    have e3 : hDw Y g d r x.1 = 0 := by
      unfold hDw
      have a : ¬ ((x.1 * (d * r) : ℕ) : ℝ) ≤ Y := by
        intro h'
        have : ((x.1 * r : ℕ) : ℝ) ≤ ((x.1 * (d * r) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hd1)
        linarith
      have b : ¬ ((r * x.1 : ℕ) : ℝ) ≤ Y / g := by
        rw [mul_comm]; intro h'; linarith
      rw [if_neg a, if_neg b, sub_zero]
    rw [e3, mul_zero, norm_zero]; simp
  · rw [norm_zero]; positivity
  · rw [norm_zero]; positivity

end Young.Hybrid
