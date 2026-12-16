/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.MellinShift

/-!
# Rapid decay of the Mellin transform of an admissible weight

`norm_mellinW_le` gives `|w̃(σ+it)| ≪ (1+|t|)^{-3}`. The bound on the shifted part of `S_∞` loses a
power `(1+|s|)^4` in the separation of variables (Lemma 5.2′), so we need more decay. Integrating
by parts `n` times (`mellinW_eq_pow`) gives `|w̃(σ+it)| ≪_n (1+|t|)^{-n}` on `ε ≤ σ ≤ 2`
(`norm_mellinW_le_pow`).
-/

open Complex Set intervalIntegral Finset

namespace Young.Hybrid

theorem add_nat_ne_zero {s : ℂ} (hs : 0 < s.re) (j : ℕ) : s + j ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h
  simp at this
  linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]

/-- **`n` integrations by parts**: `w̃(s) = ∏_{j<n} (−1/(s+j)) · I_n(s)` for `Re s > 0`. -/
theorem mellinW_eq_pow (w : YWeight) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    mellinW w s = (∏ j ∈ range n, (-(1 / (s + j)))) * mellinI w n s := by
  induction n with
  | zero => simp [mellinW_eq]
  | succ n ih =>
    rw [ih, mellinI_succ w n (add_nat_ne_zero hs n), prod_range_succ]
    push_cast
    ring

theorem exists_bound_mellinI (w : YWeight) {n : ℕ} (hn : 1 ≤ n) :
    ∃ K, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 → ‖mellinI w n s‖ ≤ K := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_wDer w n).continuousOn (s := Icc (1 / 8 : ℝ) 4)
  refine ⟨(4 : ℝ) ^ ((n : ℝ) + 1) * B * |4 - 1 / 8|, fun s hs0 hs2 ↦ ?_⟩
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
  rw [uIoc_of_le (by norm_num)] at hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hxI : x ∈ Icc (1 / 8 : ℝ) 4 := ⟨hx.1.le, hx.2⟩
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
  have hre : (s + (n : ℂ) - 1).re = s.re + n - 1 := by simp
  rw [hre]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : x ^ (s.re + n - 1) ≤ (4 : ℝ) ^ ((n : ℝ) + 1) :=
    (Real.rpow_le_rpow hx0.le hx.2 (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  exact mul_le_mul h1 (hB x hxI) (norm_nonneg _) (by positivity)

/-- **Rapid decay**: `|w̃(σ + it)| (1 + |t|)^n ≤ K` for `ε ≤ σ ≤ 2`. -/
theorem norm_mellinW_le_pow (w : YWeight) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ K, ∀ s : ℂ, ε ≤ s.re → s.re ≤ 2 → ‖mellinW w s‖ * (1 + |s.im|) ^ n ≤ K := by
  obtain ⟨K₀, hK₀⟩ := exists_bound_mellinI w (n := n + 1) (by omega)
  refine ⟨(1 / ε + 1) ^ (n + 1) * K₀, fun s hs1 hs2 ↦ ?_⟩
  have hs0 : 0 < s.re := by linarith
  have hn : 0 < ‖s‖ := lt_of_lt_of_le hs0 (re_le_norm s)
  have hprod : ‖s‖ ^ (n + 1) ≤ ∏ j ∈ range (n + 1), ‖s + j‖ := by
    have e : ‖s‖ ^ (n + 1) = ∏ _j ∈ range (n + 1), ‖s‖ := by rw [prod_const, card_range]
    rw [e]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ norm_le_norm_add_nat hs0.le j
  have hpos : 0 < ∏ j ∈ range (n + 1), ‖s + j‖ := lt_of_lt_of_le (by positivity) hprod
  have hA : ‖mellinW w s‖ * ‖s‖ ^ (n + 1) ≤ K₀ := by
    have e : ‖mellinW w s‖ * ∏ j ∈ range (n + 1), ‖s + j‖ = ‖mellinI w (n + 1) s‖ := by
      rw [mellinW_eq_pow w hs0 (n + 1), norm_mul, norm_prod, mul_right_comm, ← prod_mul_distrib]
      rw [prod_eq_one fun j _ ↦ ?_, one_mul]
      rw [norm_neg, norm_div, norm_one]
      exact div_mul_cancel₀ 1 (norm_ne_zero_iff.2 (add_nat_ne_zero hs0 j))
    calc ‖mellinW w s‖ * ‖s‖ ^ (n + 1) ≤ ‖mellinW w s‖ * ∏ j ∈ range (n + 1), ‖s + j‖ :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖mellinI w (n + 1) s‖ := e
      _ ≤ K₀ := hK₀ s hs0.le hs2
  have hB : 1 + |s.im| ≤ (1 / ε + 1) * ‖s‖ := by
    have h1 : 1 ≤ ‖s‖ / ε := by rw [le_div_iff₀ hε]; linarith [re_le_norm s]
    have h2 := abs_im_le_norm s
    have : (1 / ε + 1) * ‖s‖ = ‖s‖ / ε + ‖s‖ := by field_simp
    linarith
  have hB1 : 1 ≤ (1 / ε + 1) * ‖s‖ := le_trans (by linarith [abs_nonneg s.im]) hB
  calc ‖mellinW w s‖ * (1 + |s.im|) ^ n
      ≤ ‖mellinW w s‖ * ((1 / ε + 1) * ‖s‖) ^ (n + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc (1 + |s.im|) ^ n ≤ ((1 / ε + 1) * ‖s‖) ^ n :=
              pow_le_pow_left₀ (by positivity) hB n
          _ ≤ ((1 / ε + 1) * ‖s‖) ^ (n + 1) := pow_le_pow_right₀ hB1 (by omega)
    _ = (1 / ε + 1) ^ (n + 1) * (‖mellinW w s‖ * ‖s‖ ^ (n + 1)) := by rw [mul_pow]; ring
    _ ≤ (1 / ε + 1) ^ (n + 1) * K₀ := mul_le_mul_of_nonneg_left hA (by positivity)

end Young.Hybrid
