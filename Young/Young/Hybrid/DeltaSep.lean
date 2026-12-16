/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.ZSeries

/-!
# Separating the `δ`-factor (blueprint, Prop. 5.3, shifted integral)

In the shifted integral of `S_{≤Y}` the pair `(x, y)` enters `Z_{c, kg}` through
`δ_{kg}^{(c)}(s)` with `g = x₁x₂y₁y₂`. This factor depends only on the primes of `kg`, which are
those of `a = k x₁x₂` together with those of `b = k y₁y₂`. Inclusion–exclusion on the common
primes separates it:
`δ_{kg} = δ_a δ_b Σ_{T ⊆ P(a) ∩ P(b)} ∏_{p ∈ T} (δ_p⁻¹ − 1)` (`deltaFac_sep`).
Each summand factors into an `x`-part times a `y`-part, since `T ⊆ P(a) ∩ P(b)` iff `T ⊆ P(a)`
and `T ⊆ P(b)`. This replaces the gcd parametrisation that the paper uses at this point.
-/

open Finset

namespace Young.Hybrid

/-- `∏_{s ∪ t} f = (∏_s f)(∏_t f) Σ_{T ⊆ s ∩ t} ∏_T (f⁻¹ − 1)`. -/
theorem prod_union_eq_sum {s t : Finset ℕ} {f : ℕ → ℂ} (hf : ∀ p ∈ s ∩ t, f p ≠ 0) :
    ∏ p ∈ s ∪ t, f p =
      (∏ p ∈ s, f p) * (∏ p ∈ t, f p) * ∑ T ∈ (s ∩ t).powerset, ∏ p ∈ T, ((f p)⁻¹ - 1) := by
  have h1 : ∑ T ∈ (s ∩ t).powerset, ∏ p ∈ T, ((f p)⁻¹ - 1) = ∏ p ∈ s ∩ t, (f p)⁻¹ := by
    rw [← prod_one_add]
    exact prod_congr rfl fun p _ ↦ by ring
  have h2 : ∏ p ∈ s ∩ t, f p ≠ 0 := prod_ne_zero_iff.2 hf
  rw [h1, prod_inv_distrib, ← prod_union_inter (s₁ := s) (s₂ := t)]
  field_simp

/-- The local factor of `δ^{(c)}`: `1` at `p ∣ c`, `(1 − p^{−s}) e_p(s)⁻¹` otherwise. -/
noncomputable def deltaLoc (c : ℕ) (s : ℂ) (p : ℕ) : ℂ :=
  if p ∣ c then 1 else (1 - (p : ℂ) ^ (-s)) * (eFac p s)⁻¹

theorem deltaFac_eq_prod (c d : ℕ) (s : ℂ) :
    deltaFac c d s = ∏ p ∈ d.primeFactors, deltaLoc c s p := by
  classical
  rw [deltaFac, prod_filter]
  refine prod_congr rfl fun p _ ↦ ?_
  unfold deltaLoc
  split_ifs <;> rfl

theorem deltaLoc_ne_zero {c p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    deltaLoc c s p ≠ 0 := by
  unfold deltaLoc
  split_ifs
  · exact one_ne_zero
  · refine mul_ne_zero ?_ (inv_ne_zero (eFac_ne_zero hp hs))
    intro h
    have h1 : (p : ℂ) ^ (-s) = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_one, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
      (by exact_mod_cast hp.pos)] at h2
    have : (p : ℝ) ^ (-s).re < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by simp [hs])
    linarith

theorem primeFactors_kg {k a b c d : ℕ} (hk : k ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) :
    (k * (a * b * c * d)).primeFactors =
      (k * a * b).primeFactors ∪ (k * c * d).primeFactors := by
  simp only [Nat.primeFactors_mul, hk, ha, hb, hc, hd, ne_eq, mul_eq_zero, or_self,
    not_false_eq_true]
  ext p
  simp only [mem_union]
  tauto

/-- **The `δ`-factor separated.** For `Re s > 0` and nonzero `k, x₁, x₂, y₁, y₂`, with
`a = k x₁ x₂`, `b = k y₁ y₂`:
`δ_{k x₁x₂y₁y₂}^{(c)}(s) = δ_a δ_b Σ_{T ⊆ P(a) ∩ P(b)} ∏_{p ∈ T} (δ_p(s)⁻¹ − 1)`. -/
theorem deltaFac_sep {c k x₁ x₂ y₁ y₂ : ℕ} {s : ℂ} (hs : 0 < s.re) (hk : k ≠ 0) (hx₁ : x₁ ≠ 0)
    (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    deltaFac c (k * (x₁ * x₂ * y₁ * y₂)) s =
      deltaFac c (k * x₁ * x₂) s * deltaFac c (k * y₁ * y₂) s *
        ∑ T ∈ ((k * x₁ * x₂).primeFactors ∩ (k * y₁ * y₂).primeFactors).powerset,
          ∏ p ∈ T, ((deltaLoc c s p)⁻¹ - 1) := by
  rw [deltaFac_eq_prod, deltaFac_eq_prod, deltaFac_eq_prod,
    primeFactors_kg hk hx₁ hx₂ hy₁ hy₂]
  exact prod_union_eq_sum fun p hp ↦
    deltaLoc_ne_zero (Nat.prime_of_mem_primeFactors (mem_inter.1 hp).1) hs

theorem norm_deltaLoc_inv_le {ε : ℝ} (hε : 0 < ε) {c p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : ε ≤ s.re) : ‖(deltaLoc c s p)⁻¹‖ ≤ 2 * (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
  have h1 := two_rpow_neg_lt_one hε
  have hB : 1 ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
    rw [one_le_inv₀ (by linarith)]; linarith [show 0 < (2 : ℝ) ^ (-ε) by positivity]
  unfold deltaLoc
  split_ifs
  · rw [inv_one, norm_one]; linarith
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hs0 : 0 < s.re := lt_of_lt_of_le hε hs
    have hcp : ‖(p : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ (-ε) := by
      rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
      calc (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-ε) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (2 : ℝ) ^ (-ε) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    have hlow : 1 - (2 : ℝ) ^ (-ε) ≤ ‖1 - (p : ℂ) ^ (-s)‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
      rw [norm_one] at this; linarith
    have he : ‖eFac p s‖ ≤ 2 := by
      have h := norm_eFac_sub_one_le hp hs
      have h2 : (p : ℝ) ^ (-1 - ε) ≤ 1 / 2 := by
        calc (p : ℝ) ^ (-1 - ε) ≤ (p : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = 1 / p := by rw [Real.rpow_neg_one, one_div]
          _ ≤ 1 / 2 := by gcongr
      have := norm_le_norm_add_norm_sub' (eFac p s) 1
      rw [norm_one] at this
      linarith
    rw [mul_inv, inv_inv, norm_mul, norm_inv, mul_comm]
    exact mul_le_mul he (inv_anti₀ (by linarith) hlow) (by positivity) (by norm_num)

theorem norm_sum_powerset_prod_le (S : Finset ℕ) (x : ℕ → ℂ) :
    ‖∑ T ∈ S.powerset, ∏ p ∈ T, x p‖ ≤ ∏ p ∈ S, (1 + ‖x p‖) := by
  rw [prod_one_add]
  refine (norm_sum_le _ _).trans (sum_le_sum fun T _ ↦ ?_)
  rw [norm_prod]

/-- **The separating sum is small**: `≪_ε a^ε` on `Re s ≥ ε`. -/
theorem norm_sepSum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c a b : ℕ), a ≠ 0 → ∀ s : ℂ, ε ≤ s.re →
      ‖∑ T ∈ (a.primeFactors ∩ b.primeFactors).powerset,
          ∏ p ∈ T, ((deltaLoc c s p)⁻¹ - 1)‖ ≤ K * (a : ℝ) ^ ε := by
  set B := 2 + 2 * (1 - (2 : ℝ) ^ (-ε))⁻¹
  have h1 := two_rpow_neg_lt_one hε
  have hB : 1 ≤ B := by
    have : 0 ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ := inv_nonneg.2 (by linarith)
    linarith
  obtain ⟨K, hK, hKb⟩ := pow_card_primeFactors_le hB hε
  refine ⟨K, hK, fun c a b ha s hs ↦ ?_⟩
  refine (norm_sum_powerset_prod_le _ _).trans ?_
  refine le_trans ?_ (hKb a ha)
  calc ∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 + ‖(deltaLoc c s p)⁻¹ - 1‖)
      ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, B := by
        refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
        have hp' := Nat.prime_of_mem_primeFactors (mem_inter.1 hp).1
        have := norm_deltaLoc_inv_le hε (c := c) hp' hs
        have h2 := norm_sub_le ((deltaLoc c s p)⁻¹) 1
        rw [norm_one] at h2
        linarith
    _ = B ^ (a.primeFactors ∩ b.primeFactors).card := prod_const B
    _ ≤ B ^ a.primeFactors.card :=
        pow_le_pow_right₀ hB (card_le_card inter_subset_left)

end Young.Hybrid
