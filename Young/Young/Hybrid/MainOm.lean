/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.MainGlue
import Young.Hybrid.SInftyNear

/-!
# The sum `S^{(0)}_{∞,2}` (blueprint, Section 5.5)

The weight `R_Ω(g; m₁, m₂)` is expanded into pieces `(d, r₀, j, i, S, χ)` exactly as the near
pieces of `S_∞`, at `s = 1`, with the conductor weight
`κ_Ω(c) = 1[(c, kg) = 1] 1[4·2^j/(kQ) < r₀c ≤ Y/g] ν_c(1)/φ(c)`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid

open scoped Classical in
/-- The conductor weight of the `Ω` pieces. -/
noncomputable def kapOm (Q Y : ℝ) (k g r j c : ℕ) : ℂ :=
  if Nat.Coprime c (k * g) ∧ 4 * 2 ^ j / (k * Q) < ((r * c : ℕ) : ℝ) ∧ ((r * c : ℕ) : ℝ) ≤ Y / g then
    (c.totient : ℂ)⁻¹ * nuFac c 1 else 0

/-- The kernel at `s = 1`. -/
theorem kernel_eq_fSep_one {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (i j : ℕ) :
    (omega0 (2 * m₂ / 2 ^ i) : ℂ) *
        (if m₂ < m₁ then (omega0 (2 * ((m₁ - m₂ : ℕ) : ℝ) / 2 ^ j) : ℂ) else 0) =
      fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) 1 (ptSep (2 ^ i / 2) (2 ^ j / 2) m₁ m₂) := by
  have h := kernel_eq_fSep 1 h₁ h₂ i j
  simp only [sub_self, Complex.cpow_zero, mul_one, one_mul] at h
  exact h

open scoped Classical in
/-- **The `Ω` summand in kernel form.** -/
theorem om_summand_eq (w : YWeight) {Q T Y : ℝ} {k g d r : ℕ} (hk : k ≠ 0) (hg : g ≠ 0)
    (hsm : ∀ p, p.Prime → p ∣ r → p ∣ k * g)
    (A : ℕ × ℕ → ℂ) {N : ℝ} {u v : ℕ × ℕ} (hu : u ∈ pairs N) (hv : v ∈ pairs N)
    (x : Σ j : ℕ, DirichletCharacter ℂ j) (i j : ℕ) :
    A u * conj (A v) *
        ((if v.1 * u.2 < u.1 * v.2 then
            wHat w T (Real.log ((u.1 * v.2 : ℕ) : ℝ) - Real.log ((v.1 * u.2 : ℕ) : ℝ)) else 0) *
          (if (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧
              Nat.Coprime x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) then
            indC (u.1 * v.2) (v.1 * u.2) (d * k * r) *
              (x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))) *
              kap0 x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) *
              (if 4 * 2 ^ j / (k * Q) < ((r * x.1 : ℕ) : ℝ) ∧ ((r * x.1 : ℕ) : ℝ) ≤ Y / g then
                (omega0 (2 * ((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / 2 ^ j) : ℂ) else 0)
          else 0)) * (omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) : ℂ) =
      ∑ S ∈ (primeBox (k * g) N).powerset, (∏ p ∈ S, sepF 1 p) *
        (kapOm Q Y k g r j x.1 *
          (if orthCond (d * k * r) u v then
            twist (sepCoeff A (k * g) S 1) x u *
              conj (twist (sepCoeff' A (k * g) S 1) x v) * wHat w T (logRatio u v) *
              fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) 1
                (ptSep (2 ^ i / 2) (2 ^ j / 2) (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))
          else 0)) := by
  obtain ⟨hu1, hu2, -⟩ := mem_pairs hu
  obtain ⟨hv1, hv2, -⟩ := mem_pairs hv
  have hkg : k * g ≠ 0 := mul_ne_zero hk hg
  have hm₁ : 0 < u.1 * v.2 := Nat.mul_pos hu1 hv2
  have hm₂ : 0 < v.1 * u.2 := Nat.mul_pos hv1 hu2
  have hprod : k * g * ((u.1 * v.2) * (v.1 * u.2)) = k * g * (u.1 * u.2 * v.1 * v.2) := by ring
  have hδ := charPart_delta_eq A hkg hu hv x (s := 1) (by norm_num)
  have hker := kernel_eq_fSep_one hm₁ hm₂ i j
  rw [hprod]
  set m₁ : ℕ := u.1 * v.2 with hm₁def
  set m₂ : ℕ := v.1 * u.2 with hm₂def
  set Ωi : ℂ := (omega0 (2 * (m₂ : ℝ) / 2 ^ i) : ℂ) with hΩi
  set Ωj : ℂ := (omega0 (2 * ((m₁ - m₂ : ℕ) : ℝ) / 2 ^ j) : ℂ) with hΩj
  set fS := fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) 1
    (ptSep (2 ^ i / 2) (2 ^ j / 2) (m₁ : ℕ) (m₂ : ℕ)) with hfS
  set W := wHat w T (logRatio u v) with hW
  have hWe : wHat w T (Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ)) = W := rfl
  rw [hWe]
  have hker' : (if m₂ < m₁ then W else 0) * Ωj * Ωi = W * fS := by
    rw [← hker]; split_ifs <;> ring
  unfold kapOm
  by_cases hc : Nat.Coprime x.1 (k * g) ∧ 4 * 2 ^ j / (k * Q) < ((r * x.1 : ℕ) : ℝ) ∧
      ((r * x.1 : ℕ) : ℝ) ≤ Y / g
  swap
  · rw [if_neg hc]
    by_cases hc' : Nat.Coprime x.1 (k * g * (u.1 * u.2 * v.1 * v.2))
    · have hkc : Nat.Coprime x.1 (k * g) :=
        Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hc'
      have hcc : ¬ (4 * 2 ^ j / (k * Q) < ((r * x.1 : ℕ) : ℝ) ∧ ((r * x.1 : ℕ) : ℝ) ≤ Y / g) :=
        fun h ↦ hc ⟨hkc, h⟩
      rw [if_neg hcc]; simp
    · simp [hc']
  rw [if_pos hc]
  have e1 : A u * conj (A v) *
      ((if m₂ < m₁ then W else 0) * (if (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧
          Nat.Coprime x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) then
        indC m₁ m₂ (d * k * r) * (x.2 m₁ * conj (x.2 m₂)) *
          kap0 x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) * (if 4 * 2 ^ j / (k * Q) <
            ((r * x.1 : ℕ) : ℝ) ∧ ((r * x.1 : ℕ) : ℝ) ≤ Y / g then Ωj else 0)
        else 0)) * Ωi =
      (if Nat.Coprime x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) then
          charPart A x u v * deltaFac x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) 1 else 0) *
        (indC m₁ m₂ (d * k * r) * ((x.1.totient : ℂ)⁻¹ * nuFac x.1 1) *
          ((if m₂ < m₁ then W else 0) * Ωj * Ωi)) := by
    rw [if_pos hc.2]
    by_cases hcop : Nat.Coprime x.1 (k * g * (u.1 * u.2 * v.1 * v.2))
    · rw [if_pos (And.intro hsm hcop), if_pos hcop]
      unfold kap0
      rw [← charPart_eq_cross]
      ring
    · simp only [hcop, and_false, if_false]
      ring
  rw [e1, hδ, if_pos hc.1, sum_mul, hker']
  refine sum_congr rfl fun S _ ↦ ?_
  rw [indC_eq_orth]
  split_ifs <;> ring

open scoped Classical in
/-- The `(u, v)`-form of an `Ω` piece. -/
noncomputable def formK (w : YWeight) (T N : ℝ) (ℓ : ℕ) (M V : ℝ) (A A' : ℕ × ℕ → ℂ)
    (x : Σ j : ℕ, DirichletCharacter ℂ j) : ℂ :=
  ∑ u ∈ pairs N, ∑ v ∈ pairs N,
    if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHat w T (logRatio u v) *
      fSep omega0 omega0 (V / M) 1 (ptSep M V (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ)) else 0

open scoped Classical in
/-- **One `(u, v)` term of the `Ω` form, separated.** -/
theorem om_term_sep (w : YWeight) {Q T Y N : ℝ} {k B g : ℕ} (J₀ : ℕ → ℕ) (hk : k ≠ 0)
    (hg : g ≠ 0) (A : ℕ × ℕ → ℂ) {I : ℕ} (hI : ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) ≤ 2 ^ I)
    {u v : ℕ × ℕ} (hu : u ∈ pairs N) (hv : v ∈ pairs N) :
    A u * conj (A v) * ROm w Q T Y k B J₀ g (u.1 * v.2) (v.1 * u.2) =
      ∑ i ∈ range (I + 2), ∑ d ∈ g.divisors, ∑ r ∈ Icc 1 B, ∑ j ∈ range (J₀ g + 2),
        ∑ S ∈ (primeBox (k * g) N).powerset, ∑ x ∈ allPrim B,
          (μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) *
            (∏ p ∈ S, sepF 1 p) * (kapOm Q Y k g r j x.1 *
              (if orthCond (d * k * r) u v then
                twist (sepCoeff A (k * g) S 1) x u * conj (twist (sepCoeff' A (k * g) S 1) x v) *
                  wHat w T (logRatio u v) *
                  fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) 1
                    (ptSep (2 ^ i / 2) (2 ^ j / 2) (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))
              else 0)) := by
  obtain ⟨hu1, hu2, -⟩ := mem_pairs hu
  obtain ⟨hv1, hv2, -⟩ := mem_pairs hv
  -- the dyadic partition in `m₂`
  have hpart : ∑ i ∈ range (I + 2), (omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) : ℂ) = 1 := by
    have h1 : (1 / 2 : ℝ) ≤ ((v.1 * u.2 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((v.1 * u.2 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hv1 hu2
      linarith
    have h2 : ((v.1 * u.2 : ℕ) : ℝ) ≤ 2 ^ I := by
      refine le_trans ?_ hI
      have a : v.1 ≤ ⌊N⌋₊ := (mem_pairs_iff.1 hv).1.2
      have b : u.2 ≤ ⌊N⌋₊ := (mem_pairs_iff.1 hu).2.1.2
      exact_mod_cast Nat.mul_le_mul a b
    rw [← Complex.ofReal_sum, sum_omega0_eq_one h1 h2, Complex.ofReal_one]
  have hROm : ROm w Q T Y k B J₀ g (u.1 * v.2) (v.1 * u.2) =
      (if v.1 * u.2 < u.1 * v.2 then wHat w T (Real.log ((u.1 * v.2 : ℕ) : ℝ) - Real.log ((v.1 * u.2 : ℕ) : ℝ)) else 0) *
        wGen B k g (u.1 * v.2) (v.1 * u.2) (fun _ r c ↦ hOm Q k (J₀ g) (u.1 * v.2 - v.1 * u.2) (Y / g) (r * c)) := by
    unfold ROm; split_ifs <;> simp
  have h1 : A u * conj (A v) * ROm w Q T Y k B J₀ g (u.1 * v.2) (v.1 * u.2) = ∑ i ∈ range (I + 2),
      A u * conj (A v) * ROm w Q T Y k B J₀ g (u.1 * v.2) (v.1 * u.2) * (omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) : ℂ) := by
    rw [← mul_sum, hpart, mul_one]
  rw [h1]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hROm]
  unfold wGen hOm
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun d _ ↦ ?_
  refine sum_congr rfl fun r _ ↦ ?_
  conv_rhs => rw [sum_swap3]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hsm : ∀ p, p.Prime → p ∣ r → p ∣ k * g
  swap
  · simp [hsm]
  rw [show ∀ (P : Prop) [Decidable P] (f : ℕ → ℂ), (if P then ∑ j ∈ range (J₀ g + 2), f j else 0) =
      ∑ j ∈ range (J₀ g + 2), (if P then f j else 0) from fun P _ f ↦ by split_ifs <;> simp]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  have e := om_summand_eq w (Q := Q) (T := T) (Y := Y) (d := d) hk hg hsm A hu hv x i j
  rw [if_pos hsm, mul_one]
  have e2 := congrArg (fun z ↦ (μ d : ℂ) * z) e
  simp only [mul_sum] at e2
  convert e2 using 1
  · ring
  · exact sum_congr rfl fun S _ ↦ by ring

open scoped Classical in
/-- **The `Ω` bilinear form, separated.** -/
theorem om_form_sep (w : YWeight) {Q T Y N : ℝ} {k B g : ℕ} (J₀ : ℕ → ℕ) (hk : k ≠ 0)
    (hg : g ≠ 0) (A : ℕ × ℕ → ℂ) {I : ℕ} (hI : ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) ≤ 2 ^ I) :
    ∑ u ∈ pairs N, ∑ v ∈ pairs N, A u * conj (A v) * ROm w Q T Y k B J₀ g (u.1 * v.2) (v.1 * u.2) =
      ∑ i ∈ range (I + 2), ∑ d ∈ g.divisors, ∑ r ∈ Icc 1 B, ∑ j ∈ range (J₀ g + 2),
        ∑ S ∈ (primeBox (k * g) N).powerset,
          (μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) * (∏ p ∈ S, sepF 1 p) *
            ∑ x ∈ allPrim B, kapOm Q Y k g r j x.1 *
              formK w T N (d * k * r) (2 ^ i / 2) (2 ^ j / 2) (sepCoeff A (k * g) S 1)
                (sepCoeff' A (k * g) S 1) x := by
  rw [sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦
    om_term_sep w (Q := Q) (T := T) (Y := Y) (B := B) J₀ hk hg A hI hu hv]
  conv_lhs => rw [sum_swap3]
  refine sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [sum_swap3]
  refine sum_congr rfl fun d _ ↦ ?_
  conv_lhs => rw [sum_swap3]
  refine sum_congr rfl fun r _ ↦ ?_
  conv_lhs => rw [sum_swap3]
  refine sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [sum_swap3]
  refine sum_congr rfl fun S _ ↦ ?_
  conv_lhs => rw [sum_swap3]
  rw [mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold formK
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [mul_sum, mul_sum]
  ring

end Young.Hybrid
