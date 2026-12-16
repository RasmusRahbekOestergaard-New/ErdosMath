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

open scoped Classical in
/-- **Dyadic kernel-family bound with block-dependent constants** (the analogue of
`norm_dyadic_form_le` for the separated kernel). -/
theorem exists_dyadic_kernel_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T Bw : ℝ), 0 < T →
    (∀ x, w.w x ≤ Bw) → ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (N : ℝ) (κ : ℕ → ℂ) (M B₀ : ℕ), M ≤ B₀ →
    (∀ c, κ c ≠ 0 → c ≤ M ∧ Nat.Coprime c ℓ) → ∀ (A A' : ℕ × ℕ → ℂ) (Mk V : ℝ), 0 < Mk → 0 < V →
    ∀ (sb E : ℝ), 0 ≤ E → 4 * T ≤ sb → 2 * Real.pi / min (V / Mk) 1 ≤ sb →
    (∀ b < Nat.clog 2 M + 1, (∃ c : ℕ, (2 : ℝ) ^ b / 2 < c ∧ (c : ℝ) ≤ 2 ^ b ∧ κ c ≠ 0) →
      ∃ K D : ℝ, (∀ c : ℕ, (2 : ℝ) ^ b / 2 < c → (c : ℝ) ≤ 2 ^ b → ‖κ c‖ ≤ K) ∧ K * D ≤ E ∧
        YoungBound allΘ (2 ^ b) ℓ (2 * sb) N D) →
    (ℓ.totient : ℝ) * ‖∑ x ∈ allPrim B₀, κ x.1 * formK w T N ℓ Mk V A A' x‖ ≤
      (Nat.clog 2 M + 1 : ℕ) * (C * Bw * (T * min (V / Mk) 1) * E *
        (∑ u ∈ pairs N, ‖A u‖ ^ 2 + ∑ u ∈ pairs N, ‖A' u‖ ^ 2)) := by
  obtain ⟨C, hC, hfam⟩ := exists_family_kernel_bound
  refine ⟨C * 16, by positivity, ?_⟩
  intro w T Bw hT hB ℓ hℓ N κ M B₀ hMB hκs A A' Mk V hMk hV sb E hE hs4 hsc hblk
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  have hL : 0 < min (V / Mk) 1 := lt_min (div_pos hV hMk) one_pos
  set SA := ∑ u ∈ pairs N, ‖A u‖ ^ 2 + ∑ u ∈ pairs N, ‖A' u‖ ^ 2 with hSA
  have hSA0 : 0 ≤ SA := by positivity
  rw [sum_allPrim_dyadic (ℓ := ℓ) hMB _ fun x hx ↦ hκs x.1 (left_ne_zero_of_mul hx)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun b hb ↦ ?_).trans (le_of_eq (by rw [sum_const, card_range, nsmul_eq_mul]))
  by_cases hne : ∃ c : ℕ, (2 : ℝ) ^ b / 2 < c ∧ (c : ℝ) ≤ 2 ^ b ∧ κ c ≠ 0
  swap
  · push_neg at hne
    rw [sum_eq_zero fun x hx ↦ ?_, norm_zero, mul_zero]
    · positivity
    · obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := mem_primFam.1 hx
      have h2' : (x.1 : ℝ) ≤ 2 ^ b :=
        (Nat.cast_le.2 h2).trans (Nat.floor_le (by positivity))
      rw [hne x.1 h3 h2', zero_mul]
  obtain ⟨K, D, hK, hKD, hY⟩ := hblk b (mem_range.1 hb) hne
  obtain ⟨c₀, hc₀1, hc₀2, -⟩ := hne
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK c₀ hc₀1 hc₀2)
  set κ' : ℕ → ℂ := fun c ↦ if (2 : ℝ) ^ b / 2 < c ∧ (c : ℝ) ≤ 2 ^ b then κ c else 0 with hκ'
  have hκ'b : ∀ c, ‖κ' c‖ ≤ K := fun c ↦ by
    simp only [hκ']
    split_ifs with h
    · exact hK c h.1 h.2
    · simpa using hK0
  have hsum : ∑ x ∈ primFam (2 ^ b) ℓ, κ x.1 * formK w T N ℓ Mk V A A' x =
      ∑ x ∈ primFam (2 ^ b) ℓ, κ' x.1 * formK w T N ℓ Mk V A A' x := by
    refine sum_congr rfl fun x hx ↦ ?_
    obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := mem_primFam.1 hx
    have h2' : (x.1 : ℝ) ≤ 2 ^ b :=
      (Nat.cast_le.2 h2).trans (Nat.floor_le (by positivity))
    simp only [hκ', if_pos (And.intro h3 h2')]
  rw [hsum]
  have h := hfam w T Bw hT hB ℓ hℓ (2 ^ b) N κ' K hκ'b A A' 1 (by norm_num) (by norm_num) Mk V hMk hV
    sb D hs4 hsc hY
  unfold formK
  refine h.trans ?_
  have hn : (1 + ‖(1 : ℂ)‖) ^ 4 = 16 := by norm_num
  rw [hn]
  have hD0 : K * D ≤ E := hKD
  calc K * (C * 16 * Bw * (T * min (V / Mk) 1) * (D * SA))
      = (C * 16 * Bw * (T * min (V / Mk) 1) * SA) * (K * D) := by ring
    _ ≤ (C * 16 * Bw * (T * min (V / Mk) 1) * SA) * E := by gcongr
    _ = _ := by ring

open scoped Classical in
theorem kapOm_ne_zero {Q Y : ℝ} {k g r j c : ℕ} (h : kapOm Q Y k g r j c ≠ 0) :
    Nat.Coprime c (k * g) ∧ 4 * 2 ^ j / (k * Q) < ((r * c : ℕ) : ℝ) ∧
      ((r * c : ℕ) : ℝ) ≤ Y / g := by
  unfold kapOm at h
  by_contra h'
  exact h (if_neg h')

open scoped Classical in
/-- `|κ_Ω(c)| ≤ K Y^{2ε}/c`. -/
theorem norm_kapOm_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Q Y : ℝ) (k g r j c : ℕ), 0 ≤ Y → 0 < g → 1 ≤ r →
      ‖kapOm Q Y k g r j c‖ ≤ K * Y ^ (2 * ε) / c := by
  obtain ⟨K₁, hK₁, h₁⟩ := div_totient_le_rpow hε hε1
  obtain ⟨K₂, hK₂, h₂⟩ := norm_nuFac_le hε
  refine ⟨K₁ * K₂, by positivity, fun Q Y k g r j c hY hg hr ↦ ?_⟩
  by_cases hz : kapOm Q Y k g r j c = 0
  · rw [hz, norm_zero]; positivity
  have hf := kapOm_ne_zero hz
  have hc : c ≠ 0 := by
    rintro rfl
    apply hz
    unfold kapOm
    simp
  have hc0 : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
  have hcY : (c : ℝ) ≤ Y := by
    have h1 := hf.2.2
    push_cast at h1
    have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have h2 : (r : ℝ) * c * g ≤ Y := by rwa [le_div_iff₀ (by linarith)] at h1
    have h3 : (c : ℝ) ≤ r * c := le_mul_of_one_le_left hc0.le hr'
    have h4 : (r : ℝ) * c ≤ r * c * g := le_mul_of_one_le_right (by positivity) hg'
    linarith
  unfold kapOm
  rw [if_pos hf, norm_mul, norm_inv, Complex.norm_natCast]
  have a1 := h₁ c hc
  have a2 := h₂ c hc 1 (by simpa using hε1)
  have a4 : (c : ℝ) ^ ε ≤ Y ^ ε := Real.rpow_le_rpow hc0.le hcY hε.le
  have hY2 : Y ^ (2 * ε) = Y ^ ε * Y ^ ε := by rw [two_mul, Real.rpow_add' hY (by linarith)]
  have hφ : (0 : ℝ) < c.totient := Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero hc))
  have e : ((c.totient : ℝ))⁻¹ = (c : ℝ) / c.totient / c := by field_simp
  rw [e, hY2]
  have b1 : (c : ℝ) / c.totient ≤ K₁ * Y ^ ε := a1.trans (by gcongr)
  have b2 : ‖nuFac c 1‖ ≤ K₂ * Y ^ ε := a2.trans (by gcongr)
  calc (c : ℝ) / c.totient / c * ‖nuFac c 1‖ ≤ (K₁ * Y ^ ε) / c * (K₂ * Y ^ ε) := by gcongr
    _ = K₁ * K₂ * (Y ^ ε * Y ^ ε) / c := by ring

end Young.Hybrid
