/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SepPair
import Young.Hybrid.SepLine

/-!
# The separated integrand of the shifted-line term (Theorem 1.5, stage E2)

For a pair character `ξ(n) = \bar Φ₁(n) Φ₂(n)` mod `q`, induced to level `M`, whose Euler factors
live on the primes of a config-level modulus `L₀` (`ξ(p) = 0` for the other primes of `M`), the
integrand of the shifted-line term at `s` and `u = t₂ - t₁` is
`N'^s q^{1-2s} L(2-2s, χ₀) (-1)^{|s₁|+|s₂|} γ_{1-s}(u) · Σ'_d e_d \bar ρ₁ ρ₂ · Σ_c f_c \bar Λ₁ Λ₂`
(`e2_integrand_sep`), the shape bounded by `bilBound_sep`.
-/

open Complex Finset
open scoped ComplexConjugate

namespace Young.Hybrid

variable {q M L₀ : ℕ}

/-- `L₀` carries the Euler factors of `ξ` at level `M`. -/
structure EulerSupp (M L₀ : ℕ) (ξ : DirichletCharacter ℂ q) : Prop where
  ne : L₀ ≠ 0
  sub : L₀.primeFactors ⊆ M.primeFactors
  van : ∀ p ∈ M.primeFactors, p ∉ L₀.primeFactors → ξ p = 0

theorem char_eq_zero_of_dvd (ξ : DirichletCharacter ℂ q) {p n : ℕ} (hp : ξ p = 0) (h : p ∣ n) :
    ξ n = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, map_mul, hp, zero_mul]

theorem changeLevel_eq_ite [NeZero M] (hqM : q ∣ M) {ξ : DirichletCharacter ℂ q}
    (h : EulerSupp M L₀ ξ) (n : ℕ) :
    DirichletCharacter.changeLevel hqM ξ n = if Nat.Coprime n L₀ then ξ n else 0 := by
  by_cases hM : Nat.Coprime n M
  · have hL : Nat.Coprime n L₀ := by
      by_contra hc
      obtain ⟨p, hp, hpn, hpL⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
      have : p ∈ M.primeFactors := h.sub (Nat.mem_primeFactors.2 ⟨hp, hpL, h.ne⟩)
      exact Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hp, hpn, Nat.dvd_of_mem_primeFactors this⟩ hM
    rw [if_pos hL, changeLevel_apply_coprime hqM ξ hM]
  · rw [char_natCast_eq_zero _ hM]
    split_ifs with hL
    · obtain ⟨p, hp, hpn, hpM⟩ := Nat.Prime.not_coprime_iff_dvd.1 hM
      have hpM' : p ∈ M.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpM, NeZero.ne M⟩
      have hpL : p ∉ L₀.primeFactors := fun hm ↦
        Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hp, hpn, Nat.dvd_of_mem_primeFactors hm⟩ hL
      exact (char_eq_zero_of_dvd ξ (h.van p hpM' hpL) hpn).symm
    · rfl

theorem eulerFac_congr {ξ : DirichletCharacter ℂ q} (h : EulerSupp M L₀ ξ) (w : ℂ) :
    eulerFac M ξ w = eulerFac L₀ ξ w := by
  unfold eulerFac
  symm
  refine prod_subset h.sub fun p hpM hpL ↦ ?_
  rw [h.van p hpM hpL, zero_mul, sub_zero]

theorem EulerSupp.inv {ξ : DirichletCharacter ℂ q} (h : EulerSupp M L₀ ξ) : EulerSupp M L₀ ξ⁻¹ :=
  ⟨h.ne, h.sub, fun p hpM hpL ↦ by rw [inv_apply_eq_conj, h.van p hpM hpL, map_zero]⟩

theorem H0_congr {ξ : DirichletCharacter ℂ q} (h : EulerSupp M L₀ ξ) (u : ℝ) (s : ℂ) :
    H0 M ξ u s = H0 L₀ ξ u s := by
  unfold H0; rw [eulerFac_congr h, eulerFac_congr h.inv]

/-- The side factor of the `d`-sum: `λ_Φ(t)(g₁, g₂) λ_Φ(t)(d₁, d₂)`. -/
noncomputable def rhoD (Φ : ℕ → ℂ) (g₁ g₂ : ℕ) {L : ℕ}
    (d : Nat.factoredNumbers L.primeFactors × Nat.factoredNumbers L.primeFactors) (t : ℝ) : ℂ :=
  lamF Φ t (g₁, g₂) * lamF Φ t ((d.1 : ℕ), (d.2 : ℕ))

/-- The side factor of the `c`-sum: `λ_Φ(t)(m, n)` for `c = (m - 1, n - 1)`. -/
noncomputable def lamC (Φ : ℕ → ℂ) (t : ℝ) (c : CopPair) : ℂ :=
  lamF Φ t (c.1.1 + 1, c.1.2 + 1)

/-- The `d`-weight `(d₁ d₂)^{-(1-s)}`. -/
noncomputable def eD (s : ℂ) {L : ℕ}
    (d : Nat.factoredNumbers L.primeFactors × Nat.factoredNumbers L.primeFactors) : ℂ :=
  (((d.1 : ℕ) : ℂ)) ^ (-(1 - s)) * (((d.2 : ℕ) : ℂ)) ^ (-(1 - s))

theorem xc_coprime_iff (c : CopPair) (L : ℕ) :
    Nat.Coprime (xc c) L ↔ Nat.Coprime (c.1.1 + 1) L ∧ Nat.Coprime (c.1.2 + 1) L := by
  unfold xc; exact Nat.coprime_mul_iff_left

/-- **The separated integrand.** -/
theorem e2_integrand_sep [NeZero q] [NeZero M] (hqM : q ∣ M) {ξ : DirichletCharacter ℂ q}
    {Φ₁ Φ₂ : ℕ → ℂ} (hξ : ∀ n : ℕ, ξ n = conj (Φ₁ n) * Φ₂ n) (h : EulerSupp M L₀ ξ)
    {s₁ s₂ : Finset ℕ} (h₁ : s₁ ⊆ L₀.primeFactors) (h₂ : s₂ ⊆ L₀.primeFactors) (N' : ℝ) {s : ℂ}
    (hs : s.re < 1) (C : Finset CopPair) (t₁ t₂ : ℝ) :
    dualFac0 q M ξ (t₂ - t₁) N' s * mobCoef ξ (t₂ - t₁) s₁ s₂ *
        ∑ c ∈ C, pairCoef (DirichletCharacter.changeLevel hqM ξ) (t₂ - t₁) c.1 *
          ((xc c : ℕ) : ℂ) ^ (-(1 - s)) =
      (N' : ℂ) ^ s * (q : ℂ) ^ (1 - 2 * s) * DirichletCharacter.LFunctionTrivChar M (2 * (1 - s)) *
        (-1) ^ (s₁.card + s₂.card) * gammaFac (1 - s) (t₂ - t₁) *
        (∑' d, eD s d * (conj (rhoD Φ₁ (primeProd s₁) (primeProd s₂) (L := L₀) d t₁) *
          rhoD Φ₂ (primeProd s₁) (primeProd s₂) d t₂)) *
        ∑ c ∈ C.filter (fun c ↦ Nat.Coprime (xc c) L₀),
          ((xc c : ℕ) : ℂ) ^ (-(1 - s)) * (conj (lamC Φ₁ t₁ c) * lamC Φ₂ t₂ c) := by
  set g₁ := primeProd s₁
  set g₂ := primeProd s₂
  have hd0 : dualFac0 q M ξ (t₂ - t₁) N' s = (N' : ℂ) ^ s * ((q : ℂ) ^ (1 - 2 * s) *
      gammaFac (1 - s) (t₂ - t₁)) * DirichletCharacter.LFunctionTrivChar M (2 * (1 - s)) *
        H0 L₀ ξ (t₂ - t₁) s := by
    rw [← H0_congr h]; unfold dualFac0 H0; rw [div_eq_mul_inv]
  have hT : ∑' d, eD s d * (conj (rhoD Φ₁ g₁ g₂ (L := L₀) d t₁) * rhoD Φ₂ g₁ g₂ d t₂) =
      (conj (lamF Φ₁ t₁ (g₁, g₂)) * lamF Φ₂ t₂ (g₁, g₂)) * H0 L₀ ξ (t₂ - t₁) s := by
    rw [← (hasSum_H0 ξ L₀ (t₂ - t₁) hs).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    unfold h0Term rhoD eD
    rw [pcoef_eq_lamF hξ t₁ t₂ (factored_ne_zero d.1) (factored_ne_zero d.2), map_mul]
    ring
  have hM := mobCoef_eq_lamF hξ t₁ t₂ h₁ h₂
  have hC : ∑ c ∈ C, pairCoef (DirichletCharacter.changeLevel hqM ξ) (t₂ - t₁) c.1 *
        ((xc c : ℕ) : ℂ) ^ (-(1 - s)) =
      ∑ c ∈ C.filter (fun c ↦ Nat.Coprime (xc c) L₀),
        ((xc c : ℕ) : ℂ) ^ (-(1 - s)) * (conj (lamC Φ₁ t₁ c) * lamC Φ₂ t₂ c) := by
    rw [sum_filter]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [pairCoef_eq_pcoef]
    unfold pcoef
    simp only
    rw [inv_apply_eq_conj, changeLevel_eq_ite hqM h, changeLevel_eq_ite hqM h]
    by_cases hc : Nat.Coprime (xc c) L₀
    · rw [if_pos hc]
      obtain ⟨ha, hb⟩ := (xc_coprime_iff c L₀).1 hc
      rw [if_pos ha, if_pos hb]
      have := pcoef_eq_lamF hξ t₁ t₂ (m := c.1.1 + 1) (n := c.1.2 + 1) (by omega) (by omega)
      unfold pcoef at this
      simp only at this
      rw [inv_apply_eq_conj] at this
      unfold lamC
      push_cast at this ⊢
      rw [← this]
      ring
    · rw [if_neg hc]
      rcases not_and_or.1 (fun h' ↦ hc ((xc_coprime_iff c L₀).2 h')) with ha | hb
      · rw [if_neg ha]; ring
      · rw [if_neg hb]; simp
  rw [hd0, hM, hC, hT]
  ring

end Young.Hybrid
