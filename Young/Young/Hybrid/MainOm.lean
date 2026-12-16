/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.MainGlue
import Young.Hybrid.SInftyNear
import Young.Hybrid.ShiftT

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


theorem om_KD_le {Kp Z D₀ q X Xb Y T L r d Wf : ℝ} (hKp : 0 ≤ Kp) (hZ : 0 ≤ Z) (hD₀ : 0 ≤ D₀)
    (hq : 0 < q) (hX : 0 < X) (hXb : 0 < Xb) (hY : 0 < Y) (hT : 0 < T) (hL : 0 < L) (hr : 0 < r)
    (hd : 0 < d) (hXbq : Xb * (q * r * d) = Y * T * L) (hXW : Xb ≤ 4 * X * Wf) :
    Kp * Z * 2 / q * (D₀ / X) ≤ 8 * Kp * Z * D₀ * r * d / Y * Wf / (T * L) := by
  have hP : 0 ≤ Kp * Z * D₀ := by positivity
  have hYTL : Y * (T * L) = Xb * (q * r * d) := by rw [hXbq]; ring
  calc Kp * Z * 2 / q * (D₀ / X) = 2 * (Kp * Z * D₀) / (q * X) := by field_simp
    _ ≤ 8 * (Kp * Z * D₀) * Wf / (Xb * q) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h := mul_le_mul_of_nonneg_left hXW (show 0 ≤ 2 * (Kp * Z * D₀) * q by positivity)
        have e1 : 2 * (Kp * Z * D₀) * (Xb * q) = 2 * (Kp * Z * D₀) * q * Xb := by ring
        have e2 : 8 * (Kp * Z * D₀) * Wf * (q * X) = 2 * (Kp * Z * D₀) * q * (4 * X * Wf) := by ring
        rw [e1, e2]; exact h
    _ = 8 * Kp * Z * D₀ * r * d / Y * Wf / (T * L) := by
        rw [show 8 * Kp * Z * D₀ * r * d / Y * Wf / (T * L) =
          8 * Kp * Z * D₀ * r * d * Wf / (Y * (T * L)) by ring, hYTL]
        field_simp

theorem om_Xb_le {Xb Y T L q r d k Q V Mk g Wf : ℝ} (hXb : 0 < Xb) (hY : 0 < Y) (hT : 0 < T)
    (hq : 0 < q) (hr : 0 < r) (hk : 0 < k) (hQ : 0 < Q) (hMk : 0 < Mk) (hg : 0 < g)
    (hXbq : Xb * (q * r * d) = Y * T * L) (h8 : 8 * V < q * r * (k * Q)) (hLM : L * Mk ≤ V)
    (hd : 1 ≤ d) (hW : Y * T * k * Q / (8 * g * Mk) ≤ Wf) : Xb ≤ g * Wf := by
  have h1 : Xb * (q * r) ≤ Y * T * L := by
    rw [← hXbq]
    have : Xb * (q * r) * 1 ≤ Xb * (q * r) * d := mul_le_mul_of_nonneg_left hd (by positivity)
    linarith [show Xb * (q * r * d) = Xb * (q * r) * d by ring]
  have h2 : Y * T * L * (8 * Mk) ≤ Y * T * (8 * V) := by
    have := mul_le_mul_of_nonneg_left hLM (show 0 ≤ 8 * (Y * T) by positivity)
    linarith [show Y * T * L * (8 * Mk) = 8 * (Y * T) * (L * Mk) by ring,
      show Y * T * (8 * V) = 8 * (Y * T) * V by ring]
  have h3 : Y * T * (8 * V) ≤ Y * T * (q * r * (k * Q)) :=
    mul_le_mul_of_nonneg_left h8.le (by positivity)
  have h4 : Xb * (q * r) * (8 * Mk) ≤ Y * T * L * (8 * Mk) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have h5 : (Xb * (8 * Mk)) * (q * r) ≤ (Y * T * k * Q) * (q * r) := by
    linarith [show Xb * (q * r) * (8 * Mk) = (Xb * (8 * Mk)) * (q * r) by ring,
      show Y * T * (q * r * (k * Q)) = (Y * T * k * Q) * (q * r) by ring]
  have h6 : Xb * (8 * Mk) ≤ Y * T * k * Q := le_of_mul_le_mul_right h5 (by positivity)
  have h7 : Xb ≤ Y * T * k * Q / (8 * Mk) := by rw [le_div_iff₀ (by positivity)]; exact h6
  calc Xb ≤ Y * T * k * Q / (8 * Mk) := h7
    _ = g * (Y * T * k * Q / (8 * g * Mk)) := by field_simp
    _ ≤ g * Wf := mul_le_mul_of_nonneg_left hW hg.le

set_option maxHeartbeats 400000 in
open scoped Classical in
/-- **One `Ω` piece** `(d, r₀, i, j, S)`, with `M = 2^i/2`, `V = 2^j/2`. Each dyadic block of
conductors is bounded by the kernel-family bound, either directly with `X = min(X_b, g)`,
`X_b = Y T L/(2^b r₀ d)`, or, when `X_b < 1`, through the `t`-shift (Lemma T). -/
theorem exists_Om_piece_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ (w : YWeight) (T Bw : ℝ), 2 ≤ T → (∀ x, w.w x ≤ Bw) →
    ∀ (Q Y : ℝ) (k g d r i j : ℕ), 0 < Q → 1 ≤ Y → 1 ≤ k → d ∣ g → 1 ≤ g → 1 ≤ r →
    (∀ p, p.Prime → p ∣ r → p ∣ k * g) →
    ∀ (N : ℝ) (A A' : ℕ × ℕ → ℂ) (B₀ : ℕ) (D₀ Kc : ℝ), ⌊Y⌋₊ ≤ B₀ → 0 ≤ D₀ →
    4 * Y ^ 2 * k * T * (T * k * Q * Y / (2 * g * ((2 : ℝ) ^ i / 2)) + 7) ≤ Kc →
    (∀ (X R U : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ ℓ → X ≤ g → X * R ^ 2 * ℓ * U ≤ Kc →
      YoungBound allΘ R ℓ U N (D₀ / X)) →
    ((d * k * r).totient : ℝ) * ‖∑ x ∈ allPrim B₀, kapOm Q Y k g r j x.1 *
        formK w T N (d * k * r) (2 ^ i / 2) (2 ^ j / 2) A A' x‖ ≤
      (Nat.clog 2 ⌊Y / (g * r)⌋₊ + 1 : ℕ) * (Cp * Bw *
        (Y ^ (2 * ε) * D₀ * r * d / Y * max 1 (Y * T * k * Q / (8 * g * ((2 : ℝ) ^ i / 2)))) *
        (∑ u ∈ pairs N, ‖A u‖ ^ 2 + ∑ u ∈ pairs N, ‖A' u‖ ^ 2)) := by
  obtain ⟨Kp, hKp, hκ⟩ := norm_kapOm_le hε hε1
  obtain ⟨C, hC, hdk⟩ := exists_dyadic_kernel_le
  refine ⟨C * 8 * Kp, by positivity, ?_⟩
  intro w T Bw hT hB Q Y k g d r i j hQ hY hk hd hg hr hsm N A A' B₀ D₀ Kc hYB hD₀ hKc hΔ
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  have hd0 : d ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hd; omega
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
  have hdg : d ≤ g := Nat.le_of_dvd (by omega) hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hdg' : (d : ℝ) ≤ g := by exact_mod_cast hdg
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hY0 : (0 : ℝ) < Y := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hℓ : 1 ≤ d * k * r := Nat.one_le_iff_ne_zero.2 (by positivity)
  set Mk : ℝ := (2 : ℝ) ^ i / 2 with hMk
  set V : ℝ := (2 : ℝ) ^ j / 2 with hV
  have hMk0 : 0 < Mk := by positivity
  have hV0 : 0 < V := by positivity
  set L : ℝ := min (V / Mk) 1 with hL
  have hL0 : 0 < L := lt_min (div_pos hV0 hMk0) one_pos
  have hLV : L ≤ V / Mk := min_le_left _ _
  set sb : ℝ := 4 * T + 2 * Real.pi / L with hsb
  have hsb0 : 0 < sb := by positivity
  have hs4 : 4 * T ≤ sb := by
    rw [hsb]; have : 0 ≤ 2 * Real.pi / L := by positivity
    linarith
  have hsc : 2 * Real.pi / L ≤ sb := by rw [hsb]; linarith
  set Wf : ℝ := max 1 (Y * T * k * Q / (8 * g * Mk)) with hWf
  have hWf1 : 1 ≤ Wf := le_max_left _ _
  set E' : ℝ := 8 * Kp * Y ^ (2 * ε) * D₀ * r * d / Y * Wf with hE'
  have hE'0 : 0 ≤ E' := by positivity
  have hsupp : ∀ c, kapOm Q Y k g r j c ≠ 0 → c ≤ ⌊Y / (g * r)⌋₊ ∧ Nat.Coprime c (d * k * r) := by
    intro c hc
    have h := kapOm_ne_zero hc
    refine ⟨Nat.le_floor ?_, coprime_level_of h.1 hd hsm⟩
    have h2 := h.2.2
    push_cast at h2
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  have hMB : ⌊Y / (g * r)⌋₊ ≤ B₀ :=
    (Nat.floor_mono (div_le_self hY0.le (one_le_mul_of_one_le_of_one_le hg' hr'))).trans hYB
  have h := hdk w T Bw hT0 hB (d * k * r) hℓ N (kapOm Q Y k g r j) ⌊Y / (g * r)⌋₊ B₀ hMB hsupp
    A A' Mk V hMk0 hV0 sb (E' / (T * L)) (by positivity) hs4 hsc ?_
  · refine h.trans (le_of_eq ?_)
    rw [hE', ← hL]
    field_simp
  intro b _ ⟨c₀, hc₀1, hc₀2, hc₀⟩
  obtain ⟨-, hc₀V, hc₀Y⟩ := kapOm_ne_zero hc₀
  push_cast at hc₀V hc₀Y
  set q : ℝ := 2 ^ b with hq
  have hq1 : 1 ≤ q := one_le_pow₀ (by norm_num)
  have hq0 : 0 < q := by linarith
  have hc₀0 : (0 : ℝ) < c₀ := by linarith [show (0 : ℝ) < q / 2 by positivity]
  have hqc : q < 2 * c₀ := by linarith
  -- basic facts
  have hrcg : (r : ℝ) * c₀ * g ≤ Y := by rwa [le_div_iff₀ (by linarith)] at hc₀Y
  have h8V : 8 * V / (k * Q) < r * c₀ := by
    have : 4 * 2 ^ j / (k * Q) = 8 * V / (k * Q) := by rw [hV]; ring
    linarith
  have hVY : V < k * Q * Y / (8 * g) := by
    have h1 : 8 * V < r * c₀ * (k * Q) := by rwa [div_lt_iff₀ (by positivity)] at h8V
    rw [lt_div_iff₀ (by positivity)]
    have hkQ : (0 : ℝ) ≤ k * Q := by positivity
    have h2 : (r : ℝ) * c₀ * g * (k * Q) ≤ Y * (k * Q) := mul_le_mul_of_nonneg_right hrcg hkQ
    have h3 : 8 * V * g < r * c₀ * (k * Q) * g := mul_lt_mul_of_pos_right h1 (by linarith)
    have e : V * (8 * g) = 8 * V * g := by ring
    have e2 : (r : ℝ) * c₀ * (k * Q) * g = r * c₀ * g * (k * Q) := by ring
    have e3 : (k : ℝ) * Q * Y = Y * (k * Q) := by ring
    linarith
  have hqrg : q * r * g ≤ 2 * Y := by
    have : q * (r * g) ≤ 2 * c₀ * (r * g) := mul_le_mul_of_nonneg_right hqc.le (by positivity)
    have e1 : q * r * g = q * (r * g) := by ring
    have e2 : (2 : ℝ) * c₀ * r * g = 2 * c₀ * (r * g) := by ring
    have e3 : (r : ℝ) * c₀ * g = c₀ * (r * g) := by ring
    linarith
  have hqr8 : 8 * V / (k * Q) < q * r := by
    have : (r : ℝ) * c₀ ≤ q * r := by
      rw [mul_comm q]; exact mul_le_mul_of_nonneg_left hc₀2 (by positivity)
    linarith
  set Xb : ℝ := Y * T * L / (q * r * d) with hXb
  have hXb0 : 0 < Xb := by positivity
  have hXbq : Xb * (q * r * d) = Y * T * L := by rw [hXb]; field_simp
  -- `X_b ≤ g W_f`
  have hF1 : Xb ≤ g * Wf := by
    have h1 : 8 * V < q * r * (k * Q) := by rwa [div_lt_iff₀ (by positivity)] at hqr8
    have h2 : L * Mk ≤ V := by rwa [le_div_iff₀ hMk0] at hLV
    exact om_Xb_le hXb0 hY0 hT0 hq0 (by linarith) (by linarith) hQ hMk0 (by linarith) hXbq h1 h2 hd'
      (le_max_right _ _)
  -- the core constraint `Y T L q k (2 sb) ≤ K_c`
  have hcore : Y * T * L * q * k * (2 * sb) ≤ Kc := by
    have hLsb : L * sb = 4 * T * L + 2 * Real.pi := by rw [hsb]; field_simp
    have hTL : 4 * T * L < T * k * Q * Y / (2 * g * Mk) := by
      have h2 : L * Mk ≤ V := by rwa [le_div_iff₀ hMk0] at hLV
      rw [lt_div_iff₀ (by positivity)]
      have h3 : 4 * T * L * (2 * g * Mk) ≤ 8 * T * g * V := by
        have e : 4 * T * L * (2 * g * Mk) = 8 * T * g * (L * Mk) := by ring
        rw [e]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : 8 * T * g * V < 8 * T * g * (k * Q * Y / (8 * g)) :=
        mul_lt_mul_of_pos_left hVY (by positivity)
      have h5 : 8 * T * g * (k * Q * Y / (8 * g)) = T * k * Q * Y := by field_simp
      linarith
    have hpi : 2 * Real.pi < 7 := by have := Real.pi_lt_d2; linarith
    have hP : 4 * T * L + 2 * Real.pi ≤ T * k * Q * Y / (2 * g * Mk) + 7 := by linarith
    have hqk : 2 * Y * T * k * q ≤ 4 * Y ^ 2 * k * T := by
      have hq2 : q ≤ 2 * Y := by
        have : q * 1 ≤ q * (r * g) :=
          mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hr' hg') hq0.le
        linarith [show q * r * g = q * (r * g) by ring]
      have := mul_le_mul_of_nonneg_left hq2 (show 0 ≤ 2 * Y * T * k by positivity)
      linarith [show 2 * Y * T * k * (2 * Y) = 4 * Y ^ 2 * k * T by ring]
    calc Y * T * L * q * k * (2 * sb) = (2 * Y * T * k * q) * (L * sb) := by ring
      _ ≤ (4 * Y ^ 2 * k * T) * (T * k * Q * Y / (2 * g * Mk) + 7) := by
          rw [hLsb]
          have : 0 ≤ 4 * T * L + 2 * Real.pi := by positivity
          exact mul_le_mul hqk hP this (by positivity)
      _ ≤ Kc := hKc
  have hK : ∀ c : ℕ, q / 2 < c → (c : ℝ) ≤ q → ‖kapOm Q Y k g r j c‖ ≤ Kp * Y ^ (2 * ε) * 2 / q := by
    intro c h1 _
    have hc0 : (0 : ℝ) < c := by linarith [show (0 : ℝ) < q / 2 by positivity]
    refine (hκ Q Y k g r j c hY0.le (by omega) hr).trans ?_
    rw [div_le_div_iff₀ hc0 hq0]
    have h0 : 0 ≤ Kp * Y ^ (2 * ε) := by positivity
    have := mul_le_mul_of_nonneg_left (show q ≤ 2 * c by linarith) h0
    linarith [show Kp * Y ^ (2 * ε) * 2 * c = Kp * Y ^ (2 * ε) * (2 * c) by ring]
  have hℓ' : ((d * k * r : ℕ) : ℝ) = d * k * r := by push_cast; ring
  by_cases hX : 1 ≤ Xb
  · -- direct
    set X : ℝ := min Xb g with hXdef
    have hX1 : 1 ≤ X := le_min hX hg'
    have hXg : X ≤ g := min_le_right _ _
    have hXXb : X ≤ Xb := min_le_left _ _
    refine ⟨Kp * Y ^ (2 * ε) * 2 / q, D₀ / X, hK, ?_, ?_⟩
    · -- `K D ≤ E'/(T L)`
      have hXW : Xb ≤ 4 * X * Wf := by
        rcases le_total Xb (g : ℝ) with h | h
        · rw [hXdef, min_eq_left h]
          have : Xb * 1 ≤ Xb * Wf := mul_le_mul_of_nonneg_left hWf1 hXb0.le
          linarith
        · rw [hXdef, min_eq_right h]
          have : 0 ≤ (g : ℝ) * Wf := by positivity
          linarith
      exact om_KD_le (Z := Y ^ (2 * ε)) hKp (by positivity) hD₀ hq0 (by linarith) hXb0 hY0 hT0 hL0 (by linarith)
        (by linarith) hXbq hXW
    · refine hΔ X q (2 * sb) (d * k * r) hX1 hq1 (by linarith) hℓ hXg ?_
      rw [hℓ']
      calc X * q ^ 2 * (d * k * r) * (2 * sb) ≤ Xb * q ^ 2 * (d * k * r) * (2 * sb) := by gcongr
        _ = Y * T * L * q * k * (2 * sb) := by
            rw [show Xb * q ^ 2 * (d * k * r) * (2 * sb) = Xb * (q * r * d) * q * k * (2 * sb) by ring,
              hXbq]
        _ ≤ Kc := hcore
  · -- Lemma T
    push_neg at hX
    set U : ℝ := 2 * sb with hU
    have hU1 : 1 ≤ U := by rw [hU]; linarith
    set U'' : ℝ := max 1 (Xb * U) with hU''
    have hU''1 : 1 ≤ U'' := le_max_left _ _
    have hU''U : U'' ≤ U := max_le hU1 (by
      have := mul_le_mul_of_nonneg_right hX.le (show (0 : ℝ) ≤ U by linarith); linarith)
    have hY1 := hΔ 1 q U'' (d * k * r) le_rfl hq1 hU''1 hℓ hg' (by
      rw [hℓ', one_mul]
      rcases le_total 1 (Xb * U) with h | h
      · rw [hU'', max_eq_right h]
        calc q ^ 2 * (d * k * r) * (Xb * U) = Xb * (q * r * d) * q * k * U := by ring
          _ = Y * T * L * q * k * (2 * sb) := by rw [hXbq, hU]
          _ ≤ Kc := hcore
      · rw [hU'', max_eq_left h, mul_one]
        have b : q ^ 2 * (d * k * r) ≤ 4 * Y ^ 2 * k := by
          have h1 : q ^ 2 * (d * k * r) ≤ q ^ 2 * (g * k * r) := by gcongr
          have h2 : q ^ 2 * (g * k * r) * 1 ≤ q ^ 2 * (g * k * r) * (g * r) :=
            mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hg' hr') (by positivity)
          have h3 : q ^ 2 * (g * k * r) * (g * r) = (q * r * g) ^ 2 * k := by ring
          have h4 : (q * r * g) ^ 2 ≤ (2 * Y) ^ 2 := pow_le_pow_left₀ (by positivity) hqrg 2
          have h5 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ k by positivity)
          linarith [show (2 * Y) ^ 2 * k = 4 * Y ^ 2 * k by ring]
        have c : 4 * Y ^ 2 * k ≤ 4 * Y ^ 2 * k * T * (T * k * Q * Y / (2 * g * Mk) + 7) := by
          have h0 : 0 ≤ T * k * Q * Y / (2 * g * Mk) := by positivity
          have h1 : (1 : ℝ) ≤ T * (T * k * Q * Y / (2 * g * Mk) + 7) := by nlinarith
          have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * Y ^ 2 * k by positivity)
          linarith [show 4 * Y ^ 2 * k * (T * (T * k * Q * Y / (2 * g * Mk) + 7)) =
            4 * Y ^ 2 * k * T * (T * k * Q * Y / (2 * g * Mk) + 7) by ring]
        linarith)
    rw [div_one] at hY1
    have hY2 := youngBound_shift_T (by linarith) hU''U hD₀ hY1
    refine ⟨Kp * Y ^ (2 * ε) * 2 / q, 4 * (U / U'') * D₀, hK, ?_, hY2⟩
    have key : Xb * U ≤ U'' := le_max_right _ _
    have hU0 : 0 < U := by linarith
    have hXW : Xb ≤ 4 * (U'' / (4 * U)) * Wf := by
      rw [show 4 * (U'' / (4 * U)) * Wf = U'' * Wf / U by field_simp, le_div_iff₀ hU0]
      have : U'' * 1 ≤ U'' * Wf := mul_le_mul_of_nonneg_left hWf1 (by linarith)
      linarith
    have h := om_KD_le (Z := Y ^ (2 * ε)) hKp (by positivity) hD₀ hq0 (by positivity) hXb0 hY0 hT0 hL0 (by linarith)
      (by linarith) hXbq hXW
    rw [hE', show 4 * (U / U'') * D₀ = D₀ / (U'' / (4 * U)) by field_simp]
    exact h

open scoped Classical in
/-- An `Ω` piece vanishes when `2M ≤ n₁n₂`: then `m₂ ≥ n₁n₂ ≥ 2M` on the support. -/
theorem formK_eq_zero_of_small (w : YWeight) (T N : ℝ) (ℓ : ℕ) {Mk V : ℝ} (hMk : 0 < Mk)
    (hV : 0 < V) {A : ℕ × ℕ → ℂ} {n₁ n₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hA : BoxSupp A n₁ n₂)
    (hM : 2 * Mk ≤ n₁ * n₂) (K : ℕ) (S : Finset ℕ) (s : ℂ) (x : Σ j : ℕ, DirichletCharacter ℂ j) :
    formK w T N ℓ Mk V (sepCoeff A K S s) (sepCoeff' A K S s) x = 0 := by
  unfold formK
  refine sum_eq_zero fun u hu ↦ sum_eq_zero fun v hv ↦ ?_
  split_ifs
  swap
  · rfl
  by_cases hAu : A u = 0
  · have : sepCoeff A K S s u = 0 := by unfold sepCoeff; split_ifs <;> simp [hAu]
    simp [twist, this]
  by_cases hAv : A v = 0
  · have : sepCoeff' A K S s v = 0 := by unfold sepCoeff'; split_ifs <;> simp [hAv]
    simp [twist, this]
  obtain ⟨hu1, hu2, -⟩ := mem_pairs hu
  obtain ⟨hv1, hv2, -⟩ := mem_pairs hv
  have hm2 := (box_prod hn₁.le hn₂.le hA hAv hAu).1
  have hm₁ : (0 : ℝ) < ((u.1 * v.2 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hu1 hv2
  have hm₂ : (0 : ℝ) < ((v.1 * u.2 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hv1 hu2
  rw [fSep_ptSep omega0 omega0 1 hMk hV hm₁ hm₂]
  have h0 : omega0 (((v.1 * u.2 : ℕ) : ℝ) / Mk) = 0 := by
    refine omega0_eq_zero fun h ↦ ?_
    have h2 := h.2
    rw [div_lt_iff₀ hMk] at h2
    linarith
  rw [h0]; simp

open scoped Classical in
theorem kapOm_eq_zero_of_lt {Q Y : ℝ} {k g r j c : ℕ} (hg : 1 ≤ g) (hc : 1 ≤ c) (hr : Y < r) :
    kapOm Q Y k g r j c = 0 := by
  by_contra h
  have h2 := (kapOm_ne_zero h).2.2
  push_cast at h2
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h3 : (r : ℝ) * c * g ≤ Y := by rwa [le_div_iff₀ (by linarith)] at h2
  have h4 : (r : ℝ) ≤ r * c := le_mul_of_one_le_right (by positivity) hc'
  have h5 : (r : ℝ) * c ≤ r * c * g := le_mul_of_one_le_right (by positivity) hg'
  linarith

open scoped Classical in
/-- **One `(i, d, r₀, j)` block of the `Ω` form**, summed over `S`. -/
theorem exists_Om_S_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T Bw : ℝ), 2 ≤ T → (∀ x, w.w x ≤ Bw) →
    ∀ (Q Y : ℝ) (k g d r i j : ℕ), 0 < Q → 1 ≤ Y → 1 ≤ k → d ∣ g → 1 ≤ g → 1 ≤ r →
    ∀ (N : ℝ) (A : ℕ × ℕ → ℂ) (B₀ : ℕ) (D₀ Kc n₁ n₂ : ℝ), 1 ≤ N → 0 < n₁ → 0 < n₂ →
    BoxSupp A n₁ n₂ → ⌊Y⌋₊ ≤ B₀ → 0 ≤ D₀ →
    4 * Y ^ 2 * k * T * (T * k * Q * Y / (g * (n₁ * n₂)) + 7) ≤ Kc →
    (∀ (X R U : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ ℓ → X ≤ g → X * R ^ 2 * ℓ * U ≤ Kc →
      YoungBound allΘ R ℓ U N (D₀ / X)) →
    ‖∑ S ∈ (primeBox (k * g) N).powerset,
        (μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) * (∏ p ∈ S, sepF 1 p) *
          ∑ x ∈ allPrim B₀, kapOm Q Y k g r j x.1 *
            formK w T N (d * k * r) (2 ^ i / 2) (2 ^ j / 2) (sepCoeff A (k * g) S 1)
              (sepCoeff' A (k * g) S 1) x‖ ≤
      if (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧ (r : ℝ) ≤ Y then
        C * Bw * (g * k * Y) ^ ε * Y ^ (3 * ε) * (k * g * N) ^ (3 * ε) * (D₀ / (k * Y)) *
          max 1 (Y * T * k * Q / (4 * g * (n₁ * n₂))) * ∑ u ∈ pairs N, ‖A u‖ ^ 2
      else 0 := by
  obtain ⟨Cp, hCp, hpiece⟩ := exists_Om_piece_le hε hε1
  obtain ⟨K₁, hK₁, h₁⟩ := div_totient_le_rpow hε hε1
  obtain ⟨K₄, hK₄, h₄⟩ := clog_add_one_le hε
  obtain ⟨K₃, hK₃, h₃⟩ := sum_sepCoeff_le hε
  refine ⟨Cp * K₁ * K₄ * K₃, by positivity, ?_⟩
  intro w T Bw hT hB Q Y k g d r i j hQ hY hk hd hg hr N A B₀ D₀ Kc n₁ n₂ hN hn₁ hn₂ hA hYB hD₀
    hKc hΔ
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  have hd0 : d ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hd; omega
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
  have hdg : d ≤ g := Nat.le_of_dvd (by omega) hd
  have hY0 : (0 : ℝ) < Y := by linarith
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  set W₀ : ℝ := max 1 (Y * T * k * Q / (4 * g * (n₁ * n₂))) with hW₀
  have hW₀1 : 1 ≤ W₀ := le_max_left _ _
  have hSA0 : 0 ≤ ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by positivity
  have hRHS0 : 0 ≤ Cp * K₁ * K₄ * K₃ * Bw * (g * k * Y) ^ ε * Y ^ (3 * ε) *
      (k * g * N) ^ (3 * ε) * (D₀ / (k * Y)) * W₀ * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by positivity
  by_cases hsm : ∀ p, p.Prime → p ∣ r → p ∣ k * g
  swap
  · rw [sum_eq_zero fun S _ ↦ by rw [if_neg hsm]; ring, norm_zero]
    split_ifs <;> simp [hRHS0]
  by_cases hrY : (r : ℝ) ≤ Y
  swap
  · rw [sum_eq_zero fun S _ ↦ ?_, norm_zero]
    · split_ifs <;> simp [hRHS0]
    rw [sum_eq_zero fun x hx ↦ ?_, mul_zero]
    rw [kapOm_eq_zero_of_lt hg (mem_allPrim.1 hx).1.1 (lt_of_not_ge hrY), zero_mul]
  rw [if_pos (And.intro hsm hrY)]
  set Mk : ℝ := (2 : ℝ) ^ i / 2 with hMk
  have hMk0 : 0 < Mk := by positivity
  by_cases hsmall : 2 * Mk ≤ n₁ * n₂
  · rw [sum_eq_zero fun S _ ↦ ?_, norm_zero]
    · exact hRHS0
    rw [sum_eq_zero fun x _ ↦ ?_, mul_zero]
    rw [formK_eq_zero_of_small w T N _ hMk0 (by positivity) hn₁ hn₂ hA hsmall, mul_zero]
  push_neg at hsmall
  have hKc' : 4 * Y ^ 2 * k * T * (T * k * Q * Y / (2 * g * Mk) + 7) ≤ Kc := by
    refine le_trans ?_ hKc
    have : T * k * Q * Y / (2 * g * Mk) ≤ T * k * Q * Y / (g * (n₁ * n₂)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have : (g : ℝ) * (n₁ * n₂) ≤ g * (2 * Mk) := mul_le_mul_of_nonneg_left hsmall.le (by positivity)
      linarith
    have : 0 ≤ 4 * Y ^ 2 * k * T := by positivity
    gcongr
  have hWi : max 1 (Y * T * k * Q / (8 * g * Mk)) ≤ W₀ := by
    refine max_le_max le_rfl ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : 4 * g * (n₁ * n₂) ≤ 4 * g * (2 * Mk) :=
      mul_le_mul_of_nonneg_left hsmall.le (by positivity)
    linarith
  have hkg : k * g ≠ 0 := by positivity
  set P : ℝ := K₁ * (g * k * Y) ^ ε * (K₄ * Y ^ ε) * (Cp * Bw * Y ^ (2 * ε) * (D₀ / (k * Y)) * W₀) with hP
  have hP0 : 0 ≤ P := by positivity
  have hS : ∀ S ∈ (primeBox (k * g) N).powerset,
      ‖(μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) * (∏ p ∈ S, sepF 1 p) *
          ∑ x ∈ allPrim B₀, kapOm Q Y k g r j x.1 *
            formK w T N (d * k * r) (2 ^ i / 2) (2 ^ j / 2) (sepCoeff A (k * g) S 1)
              (sepCoeff' A (k * g) S 1) x‖ ≤
        P * (‖∏ p ∈ S, sepF 1 p‖ * ∑ u ∈ pairs N,
          (‖sepCoeff A (k * g) S 1 u‖ ^ 2 + ‖sepCoeff' A (k * g) S 1 u‖ ^ 2)) := by
    intro S _
    set SS := ∑ u ∈ pairs N, (‖sepCoeff A (k * g) S 1 u‖ ^ 2 + ‖sepCoeff' A (k * g) S 1 u‖ ^ 2)
    have hSS : SS = ∑ u ∈ pairs N, ‖sepCoeff A (k * g) S 1 u‖ ^ 2 +
        ∑ u ∈ pairs N, ‖sepCoeff' A (k * g) S 1 u‖ ^ 2 := sum_add_distrib
    have hp := hpiece w T Bw hT hB Q Y k g d r i j hQ hY hk hd hg hr hsm N (sepCoeff A (k * g) S 1)
      (sepCoeff' A (k * g) S 1) B₀ D₀ Kc hYB hD₀ hKc' hΔ
    rw [← hSS] at hp
    set Z := ‖∑ x ∈ allPrim B₀, kapOm Q Y k g r j x.1 *
      formK w T N (d * k * r) (2 ^ i / 2) (2 ^ j / 2) (sepCoeff A (k * g) S 1)
        (sepCoeff' A (k * g) S 1) x‖ with hZ
    have hℓ0 : d * k * r ≠ 0 := by positivity
    have hφ : (0 : ℝ) < (d * k * r).totient := Nat.cast_pos.2 (Nat.totient_pos.2 (by omega))
    have hSS0 : 0 ≤ SS := by positivity
    have hrd : (r : ℝ) * d / (d * k * r).totient ≤ K₁ * (g * k * Y) ^ ε := by
      have a := h₁ _ hℓ0
      have b : (r : ℝ) * d ≤ ((d * k * r : ℕ) : ℝ) := by
        push_cast
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have : (0 : ℝ) ≤ r * d := by positivity
        nlinarith
      have c : ((d * k * r : ℕ) : ℝ) ≤ g * k * Y := by
        push_cast
        have : (d : ℝ) ≤ g := by exact_mod_cast hdg
        have : (d : ℝ) * k ≤ g * k := by gcongr
        calc (d : ℝ) * k * r ≤ g * k * r := by gcongr
          _ ≤ g * k * Y := by gcongr
      calc (r : ℝ) * d / (d * k * r).totient ≤ ((d * k * r : ℕ) : ℝ) / (d * k * r).totient := by
            gcongr
        _ ≤ K₁ * ((d * k * r : ℕ) : ℝ) ^ ε := a
        _ ≤ K₁ * (g * k * Y) ^ ε := by gcongr
    have hrdk : (r : ℝ) * d / (d * k * r).totient ≤ K₁ * (g * k * Y) ^ ε / k := by
      have a := h₁ _ hℓ0
      have c : ((d * k * r : ℕ) : ℝ) ≤ g * k * Y := by
        push_cast
        have : (d : ℝ) ≤ g := by exact_mod_cast hdg
        have : (d : ℝ) * k ≤ g * k := by gcongr
        calc (d : ℝ) * k * r ≤ g * k * r := by gcongr
          _ ≤ g * k * Y := by gcongr
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have e : (r : ℝ) * d / (d * k * r).totient =
          ((d * k * r : ℕ) : ℝ) / (d * k * r).totient / k := by
        push_cast; field_simp
      rw [e]
      gcongr
      exact a.trans (by gcongr)
    have hcl : ((Nat.clog 2 ⌊Y / (g * r)⌋₊ + 1 : ℕ) : ℝ) ≤ K₄ * Y ^ ε := by
      have hY1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hY)
      have m : Nat.clog 2 ⌊Y / (g * r)⌋₊ ≤ Nat.clog 2 ⌊Y⌋₊ := by
        refine Nat.clog_mono_right 2 (Nat.floor_mono (div_le_self hY0.le ?_))
        have : (1 : ℝ) ≤ r := by exact_mod_cast hr
        exact one_le_mul_of_one_le_of_one_le hg' this
      calc ((Nat.clog 2 ⌊Y / (g * r)⌋₊ + 1 : ℕ) : ℝ) ≤ ((Nat.clog 2 ⌊Y⌋₊ + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ m
        _ ≤ K₄ * (⌊Y⌋₊ : ℝ) ^ ε := h₄ _ hY1
        _ ≤ K₄ * Y ^ ε := by gcongr; exact Nat.floor_le hY0.le
    have hZb : Z ≤ (r * d / (d * k * r).totient) * ((Nat.clog 2 ⌊Y / (g * r)⌋₊ + 1 : ℕ) : ℝ) *
        (Cp * Bw * Y ^ (2 * ε) * (D₀ / Y) * max 1 (Y * T * k * Q / (8 * g * Mk))) * SS := by
      calc Z = ((d * k * r).totient : ℝ)⁻¹ * (((d * k * r).totient : ℝ) * Z) := by field_simp
        _ ≤ ((d * k * r).totient : ℝ)⁻¹ * (((Nat.clog 2 ⌊Y / (g * r)⌋₊ + 1 : ℕ) : ℝ) *
            (Cp * Bw * (Y ^ (2 * ε) * D₀ * r * d / Y * max 1 (Y * T * k * Q / (8 * g * Mk))) * SS)) := by
            gcongr
        _ = _ := by field_simp
    have hZ' : Z ≤ P * SS := by
      refine hZb.trans ?_
      have : 0 ≤ (r : ℝ) * d / (d * k * r).totient := by positivity
      have : 0 ≤ Cp * Bw * Y ^ (2 * ε) * (D₀ / Y) * max 1 (Y * T * k * Q / (8 * g * Mk)) := by
        positivity
      calc (r * d / (d * k * r).totient) * ((Nat.clog 2 ⌊Y / (g * r)⌋₊ + 1 : ℕ) : ℝ) *
            (Cp * Bw * Y ^ (2 * ε) * (D₀ / Y) * max 1 (Y * T * k * Q / (8 * g * Mk))) * SS
          ≤ (K₁ * (g * k * Y) ^ ε / k) * (K₄ * Y ^ ε) *
            (Cp * Bw * Y ^ (2 * ε) * (D₀ / Y) * W₀) * SS := by
            gcongr
        _ = P * SS := by
            rw [hP]
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
            have hk0 : (k : ℝ) ≠ 0 := by positivity
            field_simp
    have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
    rw [if_pos hsm, mul_one, norm_mul, norm_mul]
    calc ‖(μ d : ℂ)‖ * ‖∏ p ∈ S, sepF 1 p‖ * Z ≤ 1 * ‖∏ p ∈ S, sepF 1 p‖ * (P * SS) := by gcongr
      _ = P * (‖∏ p ∈ S, sepF 1 p‖ * SS) := by ring
  refine (norm_sum_le _ _).trans ((sum_le_sum hS).trans ?_)
  rw [← mul_sum]
  have h3 := h₃ A (k * g) hkg N 1 (by simpa using hε1)
  have e : ((k * g : ℕ) : ℝ) * N = k * g * N := by push_cast; ring
  rw [e] at h3
  calc P * ∑ S ∈ (primeBox (k * g) N).powerset, ‖∏ p ∈ S, sepF 1 p‖ * ∑ u ∈ pairs N,
        (‖sepCoeff A (k * g) S 1 u‖ ^ 2 + ‖sepCoeff' A (k * g) S 1 u‖ ^ 2)
      ≤ P * (K₃ * (k * g * N) ^ (3 * ε) * ∑ u ∈ pairs N, ‖A u‖ ^ 2) := by gcongr
    _ = _ := by
      rw [hP]
      have hY3 : Y ^ (3 * ε) = Y ^ ε * Y ^ (2 * ε) := by
        rw [← Real.rpow_add hY0]; ring_nf
      rw [hY3]; ring

set_option maxHeartbeats 800000 in
open scoped Classical in
/-- **The `Ω` bilinear bound** for fixed `g`. -/
theorem exists_Om_form_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T Bw : ℝ), 2 ≤ T → (∀ x, w.w x ≤ Bw) →
    ∀ (Q Y : ℝ) (k g : ℕ) (J₀ : ℕ → ℕ), 0 < Q → 1 ≤ Y → 1 ≤ k → 1 ≤ g →
    ∀ (N : ℝ) (A : ℕ × ℕ → ℂ) (B : ℕ) (D₀ Kc n₁ n₂ : ℝ), 1 ≤ N → 0 < n₁ → 0 < n₂ →
    BoxSupp A n₁ n₂ → ⌊Y⌋₊ ≤ B → 0 ≤ D₀ →
    4 * Y ^ 2 * k * T * (T * k * Q * Y / (g * (n₁ * n₂)) + 7) ≤ Kc →
    (∀ (X R U : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ ℓ → X ≤ g → X * R ^ 2 * ℓ * U ≤ Kc →
      YoungBound allΘ R ℓ U N (D₀ / X)) →
    ‖∑ u ∈ pairs N, ∑ v ∈ pairs N, A u * conj (A v) * ROm w Q T Y k B J₀ g (u.1 * v.2) (v.1 * u.2)‖ ≤
      ((Nat.clog 2 (⌊N⌋₊ * ⌊N⌋₊) + 2 : ℕ) : ℝ) * ((J₀ g + 2 : ℕ) : ℝ) *
        (C * Bw * (Y * k * g * N) ^ (10 * ε) * (D₀ / (k * Y)) *
          max 1 (Y * T * k * Q / (4 * g * (n₁ * n₂))) * ∑ u ∈ pairs N, ‖A u‖ ^ 2) := by
  obtain ⟨C₁, hC₁, hS⟩ := exists_Om_S_le hε hε1
  obtain ⟨Cs, hCs, hsm⟩ := card_smooth_filter_le hε
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow hε
  refine ⟨Cd * Cs * C₁, by positivity, ?_⟩
  intro w T Bw hT hB Q Y k g J₀ hQ hY hk hg N A B D₀ Kc n₁ n₂ hN hn₁ hn₂ hA hYB hD₀ hKc hΔ
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  have hY0 : (0 : ℝ) < Y := by linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  set W₀ : ℝ := max 1 (Y * T * k * Q / (4 * g * (n₁ * n₂))) with hW₀
  have hW₀1 : 1 ≤ W₀ := le_max_left _ _
  set Z : ℝ := Y * k * g * N with hZ
  set G : ℝ := C₁ * Bw * (g * k * Y) ^ ε * Y ^ (3 * ε) * (k * g * N) ^ (3 * ε) * (D₀ / (k * Y)) * W₀ *
    ∑ u ∈ pairs N, ‖A u‖ ^ 2 with hG
  have hG0 : 0 ≤ G := by
    have : (0 : ℝ) ≤ N := by linarith
    positivity
  set I := Nat.clog 2 (⌊N⌋₊ * ⌊N⌋₊) with hI
  have hIb : ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) ≤ 2 ^ I := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) _
  rw [om_form_sep w J₀ (by omega) (by omega) A hIb]
  -- each `(d, r)` column
  have hdr : ∀ d ∈ g.divisors, ∑ r ∈ Icc 1 B,
      (if (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧ (r : ℝ) ≤ Y then G else 0) ≤
        Cs * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * G := by
    intro d _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hY1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hY)
    have hc := hsm (k * g) ⌊Y⌋₊ (by positivity) hY1
    have hsub : (Icc 1 B).filter (fun r ↦ (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧ (r : ℝ) ≤ Y) ⊆
        (Icc 1 ⌊Y⌋₊).filter (fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ k * g) := by
      intro r hr
      simp only [mem_filter, mem_Icc] at hr ⊢
      exact ⟨⟨hr.1.1, Nat.le_floor hr.2.2⟩, hr.2.1⟩
    have hcard := card_le_card hsub
    calc (#((Icc 1 B).filter (fun r ↦ (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧ (r : ℝ) ≤ Y)) : ℝ) * G
        ≤ (#((Icc 1 ⌊Y⌋₊).filter (fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ k * g)) : ℝ) * G := by
          gcongr
      _ ≤ (Cs * (⌊Y⌋₊ : ℝ) ^ ε * ((k * g : ℕ) : ℝ) ^ ε) * G := by gcongr
      _ ≤ Cs * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * G := by
          gcongr; exact Nat.floor_le hY0.le
  have hcol : ∑ d ∈ g.divisors, Cs * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * G ≤
      Cd * Cs * C₁ * Bw * Z ^ (10 * ε) * (D₀ / (k * Y)) * W₀ * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by
    rw [sum_const, nsmul_eq_mul]
    have hD := hdiv g (by omega)
    have hYk : (1 : ℝ) ≤ Y * k := by nlinarith
    have hYkg : (1 : ℝ) ≤ Y * k * g := by nlinarith
    have hZ1 : (1 : ℝ) ≤ Z := by rw [hZ]; nlinarith
    have b1 : (g : ℝ) ≤ Z := by rw [hZ]; nlinarith
    have b2 : Y ≤ Z := by rw [hZ]; nlinarith
    have b3 : ((k * g : ℕ) : ℝ) ≤ Z := by rw [hZ]; push_cast; nlinarith
    have b4 : (g : ℝ) * k * Y ≤ Z := by rw [hZ]; nlinarith
    have b5 : (k : ℝ) * g * N ≤ Z := by rw [hZ]; nlinarith
    have hSA : 0 ≤ ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by positivity
    have hZe : Z ^ (10 * ε) = Z ^ ε * Z ^ ε * Z ^ ε * Z ^ ε * Z ^ (3 * ε) * Z ^ (3 * ε) := by
      rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith),
        ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
      ring_nf
    calc (#g.divisors : ℝ) * (Cs * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * G)
        ≤ (Cd * (g : ℝ) ^ ε) * (Cs * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * G) := by gcongr
      _ = Cd * Cs * C₁ * Bw * ((g : ℝ) ^ ε * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * (g * k * Y) ^ ε *
            Y ^ (3 * ε) * (k * g * N) ^ (3 * ε)) * (D₀ / (k * Y)) * W₀ * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by
          rw [hG]; ring
      _ ≤ Cd * Cs * C₁ * Bw * (Z ^ ε * Z ^ ε * Z ^ ε * Z ^ ε * Z ^ (3 * ε) * Z ^ (3 * ε)) *
            (D₀ / (k * Y)) * W₀ * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by
          gcongr
      _ = _ := by rw [hZe]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ range (I + 2), ‖∑ d ∈ g.divisors, ∑ r ∈ Icc 1 B, ∑ j ∈ range (J₀ g + 2),
        ∑ S ∈ (primeBox (k * g) N).powerset,
          (μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) * (∏ p ∈ S, sepF 1 p) *
            ∑ x ∈ allPrim B, kapOm Q Y k g r j x.1 *
              formK w T N (d * k * r) (2 ^ i / 2) (2 ^ j / 2) (sepCoeff A (k * g) S 1)
                (sepCoeff' A (k * g) S 1) x‖
      ≤ ∑ i ∈ range (I + 2), ∑ d ∈ g.divisors, ∑ r ∈ Icc 1 B, ∑ j ∈ range (J₀ g + 2),
          (if (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧ (r : ℝ) ≤ Y then G else 0) := by
        refine sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans (sum_le_sum fun d hd ↦
          (norm_sum_le _ _).trans (sum_le_sum fun r hr ↦ (norm_sum_le _ _).trans
            (sum_le_sum fun j _ ↦ ?_)))
        exact hS w T Bw hT hB Q Y k g d r i j hQ hY hk (Nat.dvd_of_mem_divisors hd) hg
          (mem_Icc.1 hr).1 N A B D₀ Kc n₁ n₂ hN hn₁ hn₂ hA hYB hD₀ hKc hΔ
    _ = ((I + 2 : ℕ) : ℝ) * ((J₀ g + 2 : ℕ) : ℝ) * ∑ d ∈ g.divisors, ∑ r ∈ Icc 1 B,
          (if (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧ (r : ℝ) ≤ Y then G else 0) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
        ring
    _ ≤ ((I + 2 : ℕ) : ℝ) * ((J₀ g + 2 : ℕ) : ℝ) *
          (Cd * Cs * C₁ * Bw * Z ^ (10 * ε) * (D₀ / (k * Y)) * W₀ * ∑ u ∈ pairs N, ‖A u‖ ^ 2) := by
        gcongr
        exact (sum_le_sum hdr).trans hcol
    _ = _ := by ring

open scoped Classical in
/-- **The `Ω` sum in the original coordinates.** -/
theorem exists_Om_total_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T Bw : ℝ), 2 ≤ T → (∀ x, w.w x ≤ Bw) →
    ∀ (Q Y : ℝ) (k J : ℕ) (J₀ : ℕ → ℕ), 0 < Q → 1 ≤ Y → 1 ≤ k → (∀ g, J₀ g ≤ J) →
    ∀ (N : ℝ) (α : ℕ × ℕ → ℂ) (B : ℕ) (D₀ Kc N₁ N₂ : ℝ), 1 ≤ N → 0 < N₁ → 0 < N₂ →
    BoxSupp α N₁ N₂ → ⌊Y⌋₊ ≤ B → 0 ≤ D₀ →
    4 * Y ^ 2 * k * T * (T * k * Q * Y / (N₁ * N₂) + 7) ≤ Kc →
    (∀ (X R U C : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ C → 1 ≤ ℓ →
      X * R ^ 2 * ℓ * U ≤ Kc → X ≤ C → YoungBound allΘ R ℓ U (N / C) (D₀ / X)) →
    ‖∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
        ROm w Q T Y k B J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
          (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
          (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)‖ ≤
      ((Nat.clog 2 (⌊N⌋₊ * ⌊N⌋₊) + 2 : ℕ) : ℝ) * ((J + 2 : ℕ) : ℝ) *
        (C * Bw * (Y * k * N) ^ (10 * ε) * (D₀ / (k * Y)) *
          max 1 (Y * T * k * Q / (4 * (N₁ * N₂)))) * N ^ ε * ∑ x ∈ pairs N, ‖α x‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hOm⟩ := exists_Om_form_le hε hε1
  obtain ⟨Cg, hCg, hglue⟩ := exists_glue_le hε
  refine ⟨C₁ * Cg, by positivity, ?_⟩
  intro w T Bw hT hB Q Y k J J₀ hQ hY hk hJ N α B D₀ Kc N₁ N₂ hN hN₁ hN₂ hα hYB hD₀ hKc hΔ
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  have hY0 : (0 : ℝ) < Y := by linarith
  set W₀ : ℝ := max 1 (Y * T * k * Q / (4 * (N₁ * N₂))) with hW₀
  set Lc : ℝ := ((Nat.clog 2 (⌊N⌋₊ * ⌊N⌋₊) + 2 : ℕ) : ℝ) with hLc
  set F : ℝ := Lc * ((J + 2 : ℕ) : ℝ) * (C₁ * Bw * (Y * k * N) ^ (10 * ε) * (D₀ / (k * Y)) * W₀) with hF
  have hF0 : 0 ≤ F := by
    have : (0 : ℝ) ≤ Y * k * N := by positivity
    positivity
  have h := hglue N α (ROm w Q T Y k B J₀) F (by linarith) hF0 fun g₁ hg₁ g₂ hg₂ e₁ e₂ ↦ by
    have hg₁1 : 1 ≤ g₁ := (mem_Icc.1 hg₁).1
    have hg₂1 : 1 ≤ g₂ := (mem_Icc.1 hg₂).1
    have hg1 : 1 ≤ g₁ * g₂ := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hg' : (1 : ℝ) ≤ ((g₁ * g₂ : ℕ) : ℝ) := by exact_mod_cast hg1
    have hgpos : (0 : ℝ) < (g₁ : ℝ) * g₂ := by positivity
    by_cases hN' : 1 ≤ N / (g₁ * g₂)
    swap
    · have hempty : pairs (N / (g₁ * g₂)) = ∅ := by
        refine eq_empty_of_forall_notMem fun u hu ↦ hN' ?_
        obtain ⟨-, -, -, -, h2⟩ := mem_pairs_iff.1 hu
        have : (1 : ℝ) ≤ ((u.1 * u.2 : ℕ) : ℝ) := by
          obtain ⟨⟨a, -⟩, ⟨b, -⟩, -⟩ := mem_pairs_iff.1 hu
          exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
        linarith
      simp [hempty]
    have hg₁0 : g₁ ≠ 0 := by omega
    have hg₂0 : g₂ ≠ 0 := by omega
    have hbox := boxSupp_redCoeff (N := N) hα hg₁0 hg₂0 e₁ e₂
    have hgn : ((g₁ * g₂ : ℕ) : ℝ) * (N₁ / g₁ * (N₂ / g₂)) = N₁ * N₂ := by
      push_cast; field_simp
    have hKc' : 4 * Y ^ 2 * k * T * (T * k * Q * Y / (((g₁ * g₂ : ℕ) : ℝ) * (N₁ / g₁ * (N₂ / g₂))) + 7)
        ≤ Kc := by rw [hgn]; exact hKc
    have hb := hOm w T Bw hT hB Q Y k (g₁ * g₂) J₀ hQ hY hk hg1 (N / (g₁ * g₂))
      (redCoeff N α g₁ g₂ e₁ e₂) B D₀ Kc (N₁ / g₁) (N₂ / g₂) hN' (by positivity) (by positivity)
      hbox hYB hD₀ hKc' fun X R U ℓ h1 h2 h3 h4 h5 h6 ↦ by
        have := hΔ X R U ((g₁ * g₂ : ℕ) : ℝ) ℓ h1 h2 h3 hg' h4 h6 h5
        push_cast at this ⊢
        exact this
    have e : Y * ((k : ℝ)) * ((g₁ * g₂ : ℕ) : ℝ) * (N / (g₁ * g₂)) = Y * k * N := by
      push_cast; field_simp
    have e2 : 4 * ((g₁ * g₂ : ℕ) : ℝ) * (N₁ / g₁ * (N₂ / g₂)) = 4 * (N₁ * N₂) := by
      rw [mul_assoc, hgn]
    rw [e, e2] at hb
    refine hb.trans ?_
    have hcl : ((Nat.clog 2 (⌊N / (g₁ * g₂)⌋₊ * ⌊N / (g₁ * g₂)⌋₊) + 2 : ℕ) : ℝ) ≤ Lc := by
      rw [hLc]
      have hfl : ⌊N / (g₁ * g₂)⌋₊ ≤ ⌊N⌋₊ :=
        Nat.floor_mono (div_le_self (by linarith) (by
          have : (1 : ℝ) ≤ (g₁ : ℝ) * g₂ := by exact_mod_cast hg1
          exact this))
      exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.mul_le_mul hfl hfl)) 2
    have hJ' : ((J₀ (g₁ * g₂) + 2 : ℕ) : ℝ) ≤ ((J + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (hJ _) 2
    have h0 : 0 ≤ C₁ * Bw * (Y * k * N) ^ (10 * ε) * (D₀ / (k * Y)) * W₀ *
        ∑ u ∈ pairs (N / (g₁ * g₂)), ‖redCoeff N α g₁ g₂ e₁ e₂ u‖ ^ 2 := by
      have : (0 : ℝ) ≤ Y * k * N := by positivity
      positivity
    calc _ ≤ Lc * ((J + 2 : ℕ) : ℝ) * (C₁ * Bw * (Y * k * N) ^ (10 * ε) * (D₀ / (k * Y)) * W₀ *
          ∑ u ∈ pairs (N / (g₁ * g₂)), ‖redCoeff N α g₁ g₂ e₁ e₂ u‖ ^ 2) := by gcongr
      _ = F * ∑ u ∈ pairs (N / (g₁ * g₂)), ‖redCoeff N α g₁ g₂ e₁ e₂ u‖ ^ 2 := by rw [hF]; ring
  refine h.trans (le_of_eq ?_)
  rw [hF]; ring

end Young.Hybrid
