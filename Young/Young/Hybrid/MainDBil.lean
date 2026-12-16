/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.MainDiag
import Young.Hybrid.SInftyNear
import Young.Hybrid.Prop53Final
import Young.Hybrid.Divisor

/-!
# The error sum `𝒟` as separated bilinear forms (blueprint, Section 5.5)

For fixed `g`, the bilinear form `Σ_{u,v} A_u \bar A_v R_𝒟(g; u₁v₂, v₁u₂)` is expanded into
pieces indexed by `(d, r₀, S, χ)`: Möbius over `d ∣ g`, the `(kg)`-smooth `r₀`, the separation
subsets `S` of `δ_{kg u₁u₂v₁v₂}(1)`, and the primitive characters `χ`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid

open scoped Classical in
/-- The conductor weight of the `𝒟` pieces: `κ(c) = 1[(c, kg) = 1] ν_c(1) h_𝒟(d, r₀, c) / φ(c)`. -/
noncomputable def kapD (Y : ℝ) (k g d r c : ℕ) : ℂ :=
  if Nat.Coprime c (k * g) then (c.totient : ℂ)⁻¹ * nuFac c 1 * hDw Y g d r c else 0

open scoped Classical in
/-- The `(u, v)`-form of a piece. -/
noncomputable def formD (w : YWeight) (T N : ℝ) (ℓ : ℕ) (A A' : ℕ × ℕ → ℂ)
    (x : Σ j : ℕ, DirichletCharacter ℂ j) : ℂ :=
  ∑ u ∈ pairs N, ∑ v ∈ pairs N,
    if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHat w T (logRatio u v) else 0

open scoped Classical in
/-- **One `(u, v)` term of the `𝒟` form, separated.** -/
theorem RD_term_sep (w : YWeight) {T Y N : ℝ} {k B g : ℕ} (hk : k ≠ 0) (hg : g ≠ 0)
    (A : ℕ × ℕ → ℂ) {u v : ℕ × ℕ} (hu : u ∈ pairs N) (hv : v ∈ pairs N) :
    A u * conj (A v) * RD w T Y k B g (u.1 * v.2) (v.1 * u.2) =
      ∑ d ∈ g.divisors, ∑ r ∈ Icc 1 B, ∑ S ∈ (primeBox (k * g) N).powerset, ∑ x ∈ allPrim B,
        (μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) * (∏ p ∈ S, sepF 1 p) *
          kapD Y k g d r x.1 *
          (if orthCond (d * k * r) u v then
            twist (sepCoeff A (k * g) S 1) x u * conj (twist (sepCoeff' A (k * g) S 1) x v) *
              wHat w T (logRatio u v) else 0) := by
  have hkg : k * g ≠ 0 := mul_ne_zero hk hg
  -- one `(d, r, x)` term
  have key : ∀ d r : ℕ, ∀ x : Σ j : ℕ, DirichletCharacter ℂ j,
      A u * conj (A v) * wHat w T (logRatio u v) * ((μ d : ℂ) *
        (if (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧
            Nat.Coprime x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) then
          indC (u.1 * v.2) (v.1 * u.2) (d * k * r) * (x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))) *
            kap0 x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) * hDw Y g d r x.1
        else 0)) =
      ∑ S ∈ (primeBox (k * g) N).powerset,
        (μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) * (∏ p ∈ S, sepF 1 p) *
          kapD Y k g d r x.1 *
          (if orthCond (d * k * r) u v then
            twist (sepCoeff A (k * g) S 1) x u * conj (twist (sepCoeff' A (k * g) S 1) x v) *
              wHat w T (logRatio u v) else 0) := by
    intro d r x
    have hK : k * g * ((u.1 * v.2) * (v.1 * u.2)) = k * g * (u.1 * u.2 * v.1 * v.2) := by ring
    have hsep := charPart_delta_eq A hkg hu hv x (s := 1) (by norm_num)
    by_cases hsm : ∀ p, p.Prime → p ∣ r → p ∣ k * g
    swap
    · rw [if_neg (fun h ↦ hsm h.1), mul_zero, mul_zero]
      symm
      refine sum_eq_zero fun S _ ↦ ?_
      rw [if_neg hsm]; ring
    rw [hK]
    have hchar : x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ)) * (A u * conj (A v)) =
        charPart A x u v := by
      unfold charPart
      push_cast
      simp only [map_mul, Complex.conj_conj]
      ring
    by_cases hc : Nat.Coprime x.1 (k * g * (u.1 * u.2 * v.1 * v.2))
    · have hkc : Nat.Coprime x.1 (k * g) := Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hc
      rw [if_pos (And.intro hsm hc)]
      rw [if_pos hc, if_pos hkc] at hsep
      unfold kapD kap0
      simp only [if_pos hkc, if_pos hsm]
      rw [indC_eq_orth]
      have e : A u * conj (A v) * wHat w T (logRatio u v) * ((μ d : ℂ) *
          ((if orthCond (d * k * r) u v then (1 : ℂ) else 0) *
            (x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))) *
            ((x.1.totient : ℂ)⁻¹ * (nuFac x.1 1 * deltaFac x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) 1)) *
            hDw Y g d r x.1)) =
          (μ d : ℂ) * (if orthCond (d * k * r) u v then (1 : ℂ) else 0) * wHat w T (logRatio u v) *
            ((x.1.totient : ℂ)⁻¹ * nuFac x.1 1 * hDw Y g d r x.1) *
            (charPart A x u v * deltaFac x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) 1) := by
        rw [← hchar]; ring
      rw [e, hsep, mul_sum]
      refine sum_congr rfl fun S _ ↦ ?_
      split_ifs <;> ring
    · have hz : ∀ S, twist (sepCoeff A (k * g) S 1) x u *
          conj (twist (sepCoeff' A (k * g) S 1) x v) = 0 ∨ ¬ Nat.Coprime x.1 (k * g) := by
        intro S
        by_cases hkc : Nat.Coprime x.1 (k * g)
        · left
          refine twist_mul_eq_zero _ _ x fun h ↦ hc ?_
          have : k * g * (u.1 * u.2 * v.1 * v.2) = (k * g) * (u.1 * u.2 * v.1 * v.2) := rfl
          exact Nat.Coprime.mul_right hkc h
        · right; exact hkc
      rw [if_neg (fun h ↦ hc h.2), mul_zero, mul_zero]
      symm
      refine sum_eq_zero fun S _ ↦ ?_
      unfold kapD
      rcases hz S with h | h
      · split_ifs <;> simp [h]
      · rw [if_neg h]; ring
  unfold RD wGen
  rw [show Real.log ((u.1 * v.2 : ℕ) : ℝ) - Real.log ((v.1 * u.2 : ℕ) : ℝ) = logRatio u v from rfl]
  conv_lhs => simp only [Finset.mul_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm (s := (primeBox (k * g) N).powerset)]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← key d r x]
  ring

open scoped Classical in
/-- **Dyadic family bound with block-dependent constants.** If `κ` is supported on `c ≤ M` coprime
to `ℓ`, and on each dyadic block `(2^b/2, 2^b]` meeting its support `|κ| ≤ K_b` with
`Δ(2^b, ℓ, U, N) ≤ D_b` for `U ∈ {T/2, T, 2T}` and `K_b D_b ≤ E`, then
`φ(ℓ) |Σ_χ κ(c) formD| ≤ (⌈log₂ M⌉ + 1) B_w (3/2) E (‖A‖² + ‖A'‖²)`. -/
theorem norm_dyadic_form_le (w : YWeight) {T Bw : ℝ} (hT : 0 < T) (hB : ∀ x, w.w x ≤ Bw)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (N : ℝ) (κ : ℕ → ℂ) {M B₀ : ℕ} (hMB : M ≤ B₀)
    (hκs : ∀ c, κ c ≠ 0 → c ≤ M ∧ Nat.Coprime c ℓ) (A A' : ℕ × ℕ → ℂ) {E : ℝ} (hE : 0 ≤ E)
    (hblk : ∀ b < Nat.clog 2 M + 1, (∃ c : ℕ, (2 : ℝ) ^ b / 2 < c ∧ (c : ℝ) ≤ 2 ^ b ∧ κ c ≠ 0) →
      ∃ K D : ℝ, (∀ c : ℕ, (2 : ℝ) ^ b / 2 < c → (c : ℝ) ≤ 2 ^ b → ‖κ c‖ ≤ K) ∧ K * D ≤ E ∧
        ∀ U : ℝ, (U = T / 2 ∨ U = T ∨ U = 2 * T) → YoungBound allΘ (2 ^ b) ℓ U N D) :
    (ℓ.totient : ℝ) * ‖∑ x ∈ allPrim B₀, κ x.1 * formD w T N ℓ A A' x‖ ≤
      (Nat.clog 2 M + 1 : ℕ) * (Bw * (3 / 2 * E *
        (∑ u ∈ pairs N, ‖A u‖ ^ 2 + ∑ u ∈ pairs N, ‖A' u‖ ^ 2))) := by
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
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
  have hsum : ∑ x ∈ primFam (2 ^ b) ℓ, κ x.1 * formD w T N ℓ A A' x =
      ∑ x ∈ primFam (2 ^ b) ℓ, κ' x.1 * formD w T N ℓ A A' x := by
    refine sum_congr rfl fun x hx ↦ ?_
    obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := mem_primFam.1 hx
    have h2' : (x.1 : ℝ) ≤ 2 ^ b :=
      (Nat.cast_le.2 h2).trans (Nat.floor_le (by positivity))
    simp only [hκ', if_pos (And.intro h3 h2')]
  rw [hsum]
  have h := norm_family_le w hT hB hℓ (2 ^ b) N κ' hκ'b A A'
  unfold formD
  refine h.trans ?_
  have hb' : ∀ U, (U = T / 2 ∨ U = T ∨ U = 2 * T) →
      (youngSum allΘ (2 ^ b) ℓ U N A + youngSum allΘ (2 ^ b) ℓ U N A') / 2 ≤ D * SA / 2 := by
    intro U hU
    have h1 := hY U hU A
    have h2 := hY U hU A'
    rw [hSA, mul_add]
    linarith
  have := add_le_add (add_le_add (hb' (T / 2) (Or.inl rfl)) (hb' T (Or.inr (Or.inl rfl))))
    (hb' (2 * T) (Or.inr (Or.inr rfl)))
  calc K * Bw * ((youngSum allΘ (2 ^ b) ℓ (T / 2) N A + youngSum allΘ (2 ^ b) ℓ (T / 2) N A') / 2 +
          (youngSum allΘ (2 ^ b) ℓ T N A + youngSum allΘ (2 ^ b) ℓ T N A') / 2 +
          (youngSum allΘ (2 ^ b) ℓ (2 * T) N A + youngSum allΘ (2 ^ b) ℓ (2 * T) N A') / 2)
      ≤ K * Bw * (D * SA / 2 + D * SA / 2 + D * SA / 2) :=
        mul_le_mul_of_nonneg_left this (mul_nonneg hK0 hBw)
    _ = Bw * (3 / 2 * (K * D) * SA) := by ring
    _ ≤ Bw * (3 / 2 * E * SA) := by gcongr

theorem sum_swap3 {α β γ M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β) (r : Finset γ)
    (G : α → β → γ → M) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ r, G a b c = ∑ c ∈ r, ∑ a ∈ s, ∑ b ∈ t, G a b c := by
  calc _ = ∑ a ∈ s, ∑ c ∈ r, ∑ b ∈ t, G a b c := sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

open scoped Classical in
/-- **The `𝒟` bilinear form, separated.** -/
theorem RD_form_sep (w : YWeight) {T Y N : ℝ} {k B g : ℕ} (hk : k ≠ 0) (hg : g ≠ 0)
    (A : ℕ × ℕ → ℂ) :
    ∑ u ∈ pairs N, ∑ v ∈ pairs N, A u * conj (A v) * RD w T Y k B g (u.1 * v.2) (v.1 * u.2) =
      ∑ d ∈ g.divisors, ∑ r ∈ Icc 1 B, ∑ S ∈ (primeBox (k * g) N).powerset,
        (μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) * (∏ p ∈ S, sepF 1 p) *
          ∑ x ∈ allPrim B, kapD Y k g d r x.1 *
            formD w T N (d * k * r) (sepCoeff A (k * g) S 1) (sepCoeff' A (k * g) S 1) x := by
  rw [sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ RD_term_sep w (Y := Y) (B := B) hk hg A hu hv]
  conv_lhs => rw [sum_swap3]
  refine sum_congr rfl fun d _ ↦ ?_
  conv_lhs => rw [sum_swap3]
  refine sum_congr rfl fun r _ ↦ ?_
  conv_lhs => rw [sum_swap3]
  refine sum_congr rfl fun S _ ↦ ?_
  conv_lhs => rw [sum_swap3]
  rw [mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold formD
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  ring

open scoped Classical in
theorem hDw_facts {Y : ℝ} {g d r c : ℕ} (hdg : d ≤ g) (hg : 0 < g) :
    (hDw Y g d r c ≠ 0 → ((c * (d * r) : ℕ) : ℝ) ≤ Y ∧ Y / g < ((r * c : ℕ) : ℝ)) ∧
      ‖hDw Y g d r c‖ ≤ 1 := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have himp : ((r * c : ℕ) : ℝ) ≤ Y / g → ((c * (d * r) : ℕ) : ℝ) ≤ Y := by
    intro h
    rw [le_div_iff₀ hg'] at h
    have : ((c * (d * r) : ℕ) : ℝ) ≤ ((r * c : ℕ) : ℝ) * g := by
      push_cast
      have : (d : ℝ) ≤ g := by exact_mod_cast hdg
      have : (0 : ℝ) ≤ r * c := by positivity
      nlinarith
    linarith
  unfold hDw
  by_cases h1 : ((c * (d * r) : ℕ) : ℝ) ≤ Y <;> by_cases h2 : ((r * c : ℕ) : ℝ) ≤ Y / g
  · rw [if_pos h1, if_pos h2]; simp
  · simp only [if_pos h1, if_neg h2]
    exact ⟨fun _ ↦ ⟨h1, lt_of_not_ge h2⟩, by simp⟩
  · exact absurd (himp h2) h1
  · rw [if_neg h1, if_neg h2]; simp

open scoped Classical in
/-- `|κ_𝒟(c)| ≤ K Y^{2ε}/c`. -/
theorem norm_kapD_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : ℝ) (k g d r c : ℕ), 0 ≤ Y → 1 ≤ d → d ≤ g → 0 < g → 1 ≤ r →
      ‖kapD Y k g d r c‖ ≤ K * Y ^ (2 * ε) / c := by
  obtain ⟨K₁, hK₁, h₁⟩ := div_totient_le_rpow hε hε1
  obtain ⟨K₂, hK₂, h₂⟩ := norm_nuFac_le hε
  refine ⟨K₁ * K₂, by positivity, fun Y k g d r c hY hd hdg hg hr ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc; simp [kapD]
  by_cases hz : kapD Y k g d r c = 0
  · rw [hz, norm_zero]; positivity
  have hc0 : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
  unfold kapD at hz ⊢
  split_ifs at hz ⊢ with hcop
  swap
  · exact absurd rfl hz
  have hD := hDw_facts (Y := Y) (r := r) (c := c) hdg hg
  have hne : hDw Y g d r c ≠ 0 := fun h ↦ hz (by rw [h, mul_zero])
  have hcY : (c : ℝ) ≤ Y := by
    have := (hD.1 hne).1
    push_cast at this
    have hdr : (1 : ℝ) ≤ d * r := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      nlinarith
    nlinarith
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  have a1 := h₁ c hc
  have a2 := h₂ c hc 1 (by simpa using hε1)
  have a4 : (c : ℝ) ^ ε ≤ Y ^ ε := Real.rpow_le_rpow hc0.le hcY hε.le
  have hY2 : Y ^ (2 * ε) = Y ^ ε * Y ^ ε := by rw [two_mul, Real.rpow_add' hY (by linarith)]
  have hφ : (0 : ℝ) < c.totient := Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero hc))
  have e : ((c.totient : ℝ))⁻¹ = (c : ℝ) / c.totient / c := by field_simp
  rw [e, hY2]
  have b1 : (c : ℝ) / c.totient ≤ K₁ * Y ^ ε := a1.trans (by gcongr)
  have b2 : ‖nuFac c 1‖ ≤ K₂ * Y ^ ε := a2.trans (by gcongr)
  have hφc : 0 ≤ (c : ℝ) / c.totient := by positivity
  calc (c : ℝ) / c.totient / c * ‖nuFac c 1‖ * ‖hDw Y g d r c‖
      ≤ (K₁ * Y ^ ε) / c * (K₂ * Y ^ ε) * 1 := by gcongr; exact hD.2
    _ = K₁ * K₂ * (Y ^ ε * Y ^ ε) / c := by ring

open scoped Classical in
/-- **One `𝒟` piece.** For `d ∣ g`, `(kg)`-smooth `r₀`, and `Δ'`-type bounds
`X Δ(R, ℓ, U, N) ≤ D₀` under `X R² ℓ U ≤ K_c`, `X ≤ g`, with `K_c ≥ 8Y²kT`:
`φ(dkr₀) |Σ_χ κ_𝒟 formD| ≤ (⌈log₂ ⌊Y/(dr₀)⌋⌉ + 1) B_w (3/2) (2 K Y^{2ε} D₀ r₀ d / Y) (‖A‖² + ‖A'‖²)`. -/
theorem exists_D_piece_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Kp : ℝ, 0 ≤ Kp ∧ ∀ (w : YWeight) (T Bw : ℝ), 2 ≤ T → (∀ x, w.w x ≤ Bw) →
    ∀ (Y : ℝ) (k g d r : ℕ), 1 ≤ Y → 1 ≤ k → d ∣ g → 1 ≤ g → 1 ≤ r →
    (∀ p, p.Prime → p ∣ r → p ∣ k * g) →
    ∀ (N : ℝ) (A A' : ℕ × ℕ → ℂ) (B₀ : ℕ) (D₀ Kc : ℝ), ⌊Y⌋₊ ≤ B₀ → 0 ≤ D₀ →
    8 * Y ^ 2 * k * T ≤ Kc →
    (∀ (X R U : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ ℓ → X ≤ g → X * R ^ 2 * ℓ * U ≤ Kc →
      YoungBound allΘ R ℓ U N (D₀ / X)) →
    ((d * k * r).totient : ℝ) * ‖∑ x ∈ allPrim B₀, kapD Y k g d r x.1 *
        formD w T N (d * k * r) A A' x‖ ≤
      (Nat.clog 2 ⌊Y / (d * r)⌋₊ + 1 : ℕ) * (Bw * (3 / 2 * (2 * Kp * Y ^ (2 * ε) * D₀ * r * d / Y) *
        (∑ u ∈ pairs N, ‖A u‖ ^ 2 + ∑ u ∈ pairs N, ‖A' u‖ ^ 2))) := by
  obtain ⟨Kp, hKp, hκ⟩ := norm_kapD_le hε hε1
  refine ⟨Kp, hKp, ?_⟩
  intro w T Bw hT hB Y k g d r hY hk hd hg hr hsm N A A' B₀ D₀ Kc hYB hD₀ hKc hΔ
  have hd0 : d ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hd; omega
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
  have hdg : d ≤ g := Nat.le_of_dvd (by omega) hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hdr : (1 : ℝ) ≤ d * r := by nlinarith
  have hY0 : (0 : ℝ) < Y := by linarith
  have hℓ : 1 ≤ d * k * r := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hsupp : ∀ c, kapD Y k g d r c ≠ 0 →
      Nat.Coprime c (k * g) ∧ ((c * (d * r) : ℕ) : ℝ) ≤ Y ∧ Y / g < ((r * c : ℕ) : ℝ) := by
    intro c hc
    unfold kapD at hc
    split_ifs at hc with hcop
    · refine ⟨hcop, (hDw_facts hdg (by omega)).1 fun h ↦ hc ?_⟩
      rw [h, mul_zero]
    · exact absurd rfl hc
  have hcM : ∀ c : ℕ, ((c * (d * r) : ℕ) : ℝ) ≤ Y → c ≤ ⌊Y / (d * r)⌋₊ := by
    intro c h
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by linarith)]
    push_cast at h
    linarith
  have hMB : ⌊Y / (d * r)⌋₊ ≤ B₀ :=
    (Nat.floor_mono (div_le_self hY0.le hdr)).trans hYB
  refine norm_dyadic_form_le w (by linarith) hB hℓ N _ hMB (fun c hc ↦ by
      have h := hsupp c hc
      exact ⟨hcM c h.2.1, coprime_level_of h.1 hd hsm⟩) A A' (by positivity) ?_
  intro b _ ⟨c₀, hc₀1, hc₀2, hc₀⟩
  obtain ⟨-, hc₀Y, hc₀g⟩ := hsupp c₀ hc₀
  push_cast at hc₀Y hc₀g
  set q : ℝ := 2 ^ b with hq
  have hq1 : 1 ≤ q := one_le_pow₀ (by norm_num)
  set X : ℝ := max 1 (Y / (r * d * q)) with hX
  have hX1 : 1 ≤ X := le_max_left _ _
  have hX0 : 0 < X := by linarith
  have hXlow : Y / (r * d * q) ≤ X := le_max_right _ _
  refine ⟨Kp * Y ^ (2 * ε) * 2 / q, D₀ / X, ?_, ?_, ?_⟩
  · intro c h1 h2
    have hc0 : (0 : ℝ) < c := by linarith [show (0 : ℝ) < q / 2 by positivity]
    refine (hκ Y k g d r c hY0.le hd1 hdg (by omega) hr).trans ?_
    rw [div_le_div_iff₀ hc0 (by positivity)]
    have : 0 ≤ Kp * Y ^ (2 * ε) := by positivity
    nlinarith
  · have hXq : Y / (r * d) ≤ X * q := by
      have := mul_le_mul_of_nonneg_right hXlow (by positivity : (0 : ℝ) ≤ q)
      rwa [show Y / (r * d * q) * q = Y / (r * d) by field_simp] at this
    have h1 : D₀ / X ≤ D₀ * (r * d * q) / Y := by
      rw [div_le_div_iff₀ hX0 hY0]
      have : Y ≤ X * q * (r * d) := by
        rw [div_le_iff₀ (by positivity)] at hXq; linarith
      nlinarith
    calc Kp * Y ^ (2 * ε) * 2 / q * (D₀ / X)
        ≤ Kp * Y ^ (2 * ε) * 2 / q * (D₀ * (r * d * q) / Y) := by gcongr
      _ = 2 * Kp * Y ^ (2 * ε) * D₀ * r * d / Y := by field_simp
  · intro U hU
    have hU1 : 1 ≤ U := by rcases hU with rfl | rfl | rfl <;> linarith
    have hU2 : U ≤ 2 * T := by rcases hU with rfl | rfl | rfl <;> linarith
    refine hΔ X q U (d * k * r) hX1 hq1 hU1 hℓ ?_ ?_
    · refine max_le hg' ?_
      rw [div_le_iff₀ (by positivity)]
      have h1 : Y < g * (r * c₀) := by
        rw [div_lt_iff₀ (by linarith)] at hc₀g; linarith
      have h2 : (c₀ : ℝ) ≤ d * q := by nlinarith
      have h3 : (r : ℝ) * c₀ ≤ r * (d * q) := mul_le_mul_of_nonneg_left h2 (by linarith)
      have h4 : (g : ℝ) * (r * c₀) ≤ g * (r * (d * q)) := mul_le_mul_of_nonneg_left h3 (by linarith)
      nlinarith
    · -- `X q ≤ 2Y/(dr)` and `q ≤ 2Y/(dr)`
      have hqc : q ≤ 2 * c₀ := by linarith
      have hc₀Y' : (c₀ : ℝ) * (d * r) ≤ Y := hc₀Y
      have hQ : q * (d * r) ≤ 2 * Y :=
        calc q * (d * r) ≤ 2 * c₀ * (d * r) := mul_le_mul_of_nonneg_right hqc (by positivity)
          _ ≤ 2 * Y := by linarith
      have hP : X * q * (d * r) ≤ 2 * Y := by
        rcases le_total 1 (Y / (r * d * q)) with h | h
        · rw [hX, max_eq_right h, show Y / (r * d * q) * q * (d * r) = Y by field_simp]; linarith
        · rw [hX, max_eq_left h, one_mul]; exact hQ
      push_cast
      have hP0 : 0 ≤ X * q := by positivity
      have h4 : X * q * q * (d * r) ≤ 4 * Y ^ 2 := by
        have : X * q * (d * r) * (q * (d * r)) ≤ 2 * Y * (2 * Y) :=
          mul_le_mul hP hQ (by positivity) (by positivity)
        have h5 : X * q * q * (d * r) ≤ X * q * q * (d * r) * (d * r) :=
          le_mul_of_one_le_right (by positivity) hdr
        nlinarith
      calc X * q ^ 2 * (d * k * r) * U = (X * q * q * (d * r)) * k * U := by ring
        _ ≤ 4 * Y ^ 2 * k * (2 * T) := by
          have : 0 ≤ X * q * q * (d * r) := by positivity
          gcongr
        _ = 8 * Y ^ 2 * k * T := by ring
        _ ≤ Kc := hKc

open scoped Classical in
theorem kapD_eq_zero_of_lt {Y : ℝ} {k g d r c : ℕ} (hd : 1 ≤ d) (hdg : d ≤ g) (hg : 0 < g)
    (hc : 1 ≤ c) (hr : Y < r) : kapD Y k g d r c = 0 := by
  by_contra h
  unfold kapD at h
  split_ifs at h with hcop
  · have hne : hDw Y g d r c ≠ 0 := fun h' ↦ h (by rw [h', mul_zero])
    have := ((hDw_facts (Y := Y) (r := r) (c := c) hdg hg).1 hne).1
    push_cast at this
    have h1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
    have h2 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h3 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have h4 : (1 : ℝ) ≤ c * d := by nlinarith
    have h5 : (r : ℝ) ≤ c * d * r := le_mul_of_one_le_left h3 h4
    have h6 : (c : ℝ) * (d * r) = c * d * r := by ring
    linarith
  · exact h rfl

open scoped Classical in
/-- **One `(d, r₀)` block of the `𝒟` form**, summed over `S`. -/
theorem exists_D_dr_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T Bw : ℝ), 2 ≤ T → (∀ x, w.w x ≤ Bw) →
    ∀ (Y : ℝ) (k g d r : ℕ), 1 ≤ Y → 1 ≤ k → d ∣ g → 1 ≤ g → 1 ≤ r →
    ∀ (N : ℝ) (A : ℕ × ℕ → ℂ) (B₀ : ℕ) (D₀ Kc : ℝ), 1 ≤ N → ⌊Y⌋₊ ≤ B₀ → 0 ≤ D₀ →
    8 * Y ^ 2 * k * T ≤ Kc →
    (∀ (X R U : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ ℓ → X ≤ g → X * R ^ 2 * ℓ * U ≤ Kc →
      YoungBound allΘ R ℓ U N (D₀ / X)) →
    ‖∑ S ∈ (primeBox (k * g) N).powerset,
        (μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) * (∏ p ∈ S, sepF 1 p) *
          ∑ x ∈ allPrim B₀, kapD Y k g d r x.1 *
            formD w T N (d * k * r) (sepCoeff A (k * g) S 1) (sepCoeff' A (k * g) S 1) x‖ ≤
      if (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧ (r : ℝ) ≤ Y then
        C * Bw * (g * k * Y) ^ ε * Y ^ (3 * ε) * (k * g * N) ^ (3 * ε) * (D₀ / (k * Y)) *
          ∑ u ∈ pairs N, ‖A u‖ ^ 2
      else 0 := by
  obtain ⟨Kp, hKp, hpiece⟩ := exists_D_piece_le hε hε1
  obtain ⟨K₁, hK₁, h₁⟩ := div_totient_le_rpow hε hε1
  obtain ⟨K₄, hK₄, h₄⟩ := clog_add_one_le hε
  obtain ⟨K₃, hK₃, h₃⟩ := sum_sepCoeff_le hε
  refine ⟨3 * Kp * K₁ * K₄ * K₃, by positivity, ?_⟩
  intro w T Bw hT hB Y k g d r hY hk hd hg hr N A B₀ D₀ Kc hN hYB hD₀ hKc hΔ
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  have hd0 : d ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hd; omega
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
  have hdg : d ≤ g := Nat.le_of_dvd (by omega) hd
  have hY0 : (0 : ℝ) < Y := by linarith
  have hSA0 : 0 ≤ ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by positivity
  have hRHS0 : 0 ≤ 3 * Kp * K₁ * K₄ * K₃ * Bw * (g * k * Y) ^ ε * Y ^ (3 * ε) *
      (k * g * N) ^ (3 * ε) * (D₀ / (k * Y)) * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by positivity
  by_cases hsm : ∀ p, p.Prime → p ∣ r → p ∣ k * g
  swap
  · rw [sum_eq_zero fun S _ ↦ by rw [if_neg hsm]; ring, norm_zero]
    split_ifs <;> simp [hRHS0]
  by_cases hrY : (r : ℝ) ≤ Y
  swap
  · rw [sum_eq_zero fun S _ ↦ ?_, norm_zero]
    · split_ifs <;> simp [hRHS0]
    rw [sum_eq_zero fun x hx ↦ ?_, mul_zero]
    rw [kapD_eq_zero_of_lt hd1 hdg (by omega) (mem_allPrim.1 hx).1.1 (lt_of_not_ge hrY), zero_mul]
  rw [if_pos (And.intro hsm hrY)]
  have hkg : k * g ≠ 0 := by positivity
  set P : ℝ := K₁ * (g * k * Y) ^ ε * (K₄ * Y ^ ε) * (Bw * 3 * Kp * Y ^ (2 * ε) * D₀ / (k * Y)) with hP
  have hP0 : 0 ≤ P := by positivity
  have hS : ∀ S ∈ (primeBox (k * g) N).powerset,
      ‖(μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) * (∏ p ∈ S, sepF 1 p) *
          ∑ x ∈ allPrim B₀, kapD Y k g d r x.1 *
            formD w T N (d * k * r) (sepCoeff A (k * g) S 1) (sepCoeff' A (k * g) S 1) x‖ ≤
        P * (‖∏ p ∈ S, sepF 1 p‖ * ∑ u ∈ pairs N,
          (‖sepCoeff A (k * g) S 1 u‖ ^ 2 + ‖sepCoeff' A (k * g) S 1 u‖ ^ 2)) := by
    intro S _
    set SS := ∑ u ∈ pairs N, (‖sepCoeff A (k * g) S 1 u‖ ^ 2 + ‖sepCoeff' A (k * g) S 1 u‖ ^ 2)
    have hSS : SS = ∑ u ∈ pairs N, ‖sepCoeff A (k * g) S 1 u‖ ^ 2 +
        ∑ u ∈ pairs N, ‖sepCoeff' A (k * g) S 1 u‖ ^ 2 := sum_add_distrib
    have hp := hpiece w T Bw hT hB Y k g d r hY hk hd hg hr hsm N (sepCoeff A (k * g) S 1)
      (sepCoeff' A (k * g) S 1) B₀ D₀ Kc hYB hD₀ hKc hΔ
    rw [← hSS] at hp
    set Z := ‖∑ x ∈ allPrim B₀, kapD Y k g d r x.1 *
      formD w T N (d * k * r) (sepCoeff A (k * g) S 1) (sepCoeff' A (k * g) S 1) x‖ with hZ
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
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have a := h₁ _ hℓ0
      have c : ((d * k * r : ℕ) : ℝ) ≤ g * k * Y := by
        push_cast
        have : (d : ℝ) ≤ g := by exact_mod_cast hdg
        have : (d : ℝ) * k ≤ g * k := by gcongr
        calc (d : ℝ) * k * r ≤ g * k * r := by gcongr
          _ ≤ g * k * Y := by gcongr
      have e : (r : ℝ) * d / (d * k * r).totient =
          ((d * k * r : ℕ) : ℝ) / (d * k * r).totient / k := by
        push_cast; field_simp
      rw [e]
      gcongr
      exact a.trans (by gcongr)
    have hcl : ((Nat.clog 2 ⌊Y / (d * r)⌋₊ + 1 : ℕ) : ℝ) ≤ K₄ * Y ^ ε := by
      have hY1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hY)
      have m : Nat.clog 2 ⌊Y / (d * r)⌋₊ ≤ Nat.clog 2 ⌊Y⌋₊ := by
        refine Nat.clog_mono_right 2 (Nat.floor_mono (div_le_self hY0.le ?_))
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        have : (1 : ℝ) ≤ r := by exact_mod_cast hr
        nlinarith
      calc ((Nat.clog 2 ⌊Y / (d * r)⌋₊ + 1 : ℕ) : ℝ) ≤ ((Nat.clog 2 ⌊Y⌋₊ + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ m
        _ ≤ K₄ * (⌊Y⌋₊ : ℝ) ^ ε := h₄ _ hY1
        _ ≤ K₄ * Y ^ ε := by gcongr; exact Nat.floor_le hY0.le
    have hZb : Z ≤ (r * d / (d * k * r).totient) * ((Nat.clog 2 ⌊Y / (d * r)⌋₊ + 1 : ℕ) : ℝ) *
        (Bw * 3 * Kp * Y ^ (2 * ε) * D₀ / Y) * SS := by
      calc Z = ((d * k * r).totient : ℝ)⁻¹ * (((d * k * r).totient : ℝ) * Z) := by field_simp
        _ ≤ ((d * k * r).totient : ℝ)⁻¹ * (((Nat.clog 2 ⌊Y / (d * r)⌋₊ + 1 : ℕ) : ℝ) *
            (Bw * (3 / 2 * (2 * Kp * Y ^ (2 * ε) * D₀ * r * d / Y) * SS))) := by gcongr
        _ = _ := by field_simp
    have hZ' : Z ≤ P * SS := by
      refine hZb.trans ?_
      have : 0 ≤ Bw * 3 * Kp * Y ^ (2 * ε) * D₀ / Y := by positivity
      have : 0 ≤ (r : ℝ) * d / (d * k * r).totient := by positivity
      calc (r * d / (d * k * r).totient) * ((Nat.clog 2 ⌊Y / (d * r)⌋₊ + 1 : ℕ) : ℝ) *
            (Bw * 3 * Kp * Y ^ (2 * ε) * D₀ / Y) * SS
          ≤ (K₁ * (g * k * Y) ^ ε / k) * (K₄ * Y ^ ε) * (Bw * 3 * Kp * Y ^ (2 * ε) * D₀ / Y) * SS := by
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

open scoped Classical in
/-- **The `𝒟` bilinear bound** for fixed `g`:
`|Σ_{u,v} A_u \bar A_v R_𝒟(g; u₁v₂, v₁u₂)| ≪ B_w (YkgN)^{10ε} (D₀/Y) ‖A‖²`. -/
theorem exists_D_form_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T Bw : ℝ), 2 ≤ T → (∀ x, w.w x ≤ Bw) →
    ∀ (Y : ℝ) (k g : ℕ), 1 ≤ Y → 1 ≤ k → 1 ≤ g →
    ∀ (N : ℝ) (A : ℕ × ℕ → ℂ) (B : ℕ) (D₀ Kc : ℝ), 1 ≤ N → ⌊Y⌋₊ ≤ B → 0 ≤ D₀ →
    8 * Y ^ 2 * k * T ≤ Kc →
    (∀ (X R U : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ ℓ → X ≤ g → X * R ^ 2 * ℓ * U ≤ Kc →
      YoungBound allΘ R ℓ U N (D₀ / X)) →
    ‖∑ u ∈ pairs N, ∑ v ∈ pairs N, A u * conj (A v) * RD w T Y k B g (u.1 * v.2) (v.1 * u.2)‖ ≤
      C * Bw * (Y * k * g * N) ^ (10 * ε) * (D₀ / (k * Y)) * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hdr⟩ := exists_D_dr_le hε hε1
  obtain ⟨Cs, hCs, hsm⟩ := card_smooth_filter_le hε
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow hε
  refine ⟨Cd * Cs * C₁, by positivity, ?_⟩
  intro w T Bw hT hB Y k g hY hk hg N A B D₀ Kc hN hYB hD₀ hKc hΔ
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  have hY0 : (0 : ℝ) < Y := by linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  set Z : ℝ := Y * k * g * N with hZ
  set G : ℝ := C₁ * Bw * (g * k * Y) ^ ε * Y ^ (3 * ε) * (k * g * N) ^ (3 * ε) * (D₀ / (k * Y)) *
    ∑ u ∈ pairs N, ‖A u‖ ^ 2 with hG
  have hG0 : 0 ≤ G := by positivity
  rw [RD_form_sep w (by omega) (by omega) A]
  refine (norm_sum_le _ _).trans ?_
  have hd : ∀ d ∈ g.divisors, ‖∑ r ∈ Icc 1 B, ∑ S ∈ (primeBox (k * g) N).powerset,
      (μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) * (∏ p ∈ S, sepF 1 p) *
        ∑ x ∈ allPrim B, kapD Y k g d r x.1 *
          formD w T N (d * k * r) (sepCoeff A (k * g) S 1) (sepCoeff' A (k * g) S 1) x‖ ≤
      Cs * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * G := by
    intro d hd
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun r hr ↦ hdr w T Bw hT hB Y k g d r hY hk hdg hg (mem_Icc.1 hr).1 N A B
      D₀ Kc hN hYB hD₀ hKc hΔ).trans ?_
    rw [← sum_filter]
    rw [sum_const, nsmul_eq_mul]
    have hY1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hY)
    have hc := hsm (k * g) ⌊Y⌋₊ (by positivity) hY1
    have hsub : (Icc 1 B).filter (fun r ↦ (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧ (r : ℝ) ≤ Y) ⊆
        (Icc 1 ⌊Y⌋₊).filter (fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ k * g) := by
      intro r hr
      simp only [mem_filter, mem_Icc] at hr ⊢
      exact ⟨⟨hr.1.1, Nat.le_floor hr.2.2⟩, hr.2.1⟩
    have hcard := card_le_card hsub
    have e : (G = C₁ * Bw * (g * k * Y) ^ ε * Y ^ (3 * ε) * (k * g * N) ^ (3 * ε) * (D₀ / (k * Y)) *
      ∑ u ∈ pairs N, ‖A u‖ ^ 2) := hG
    rw [← e]
    calc (#((Icc 1 B).filter (fun r ↦ (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧ (r : ℝ) ≤ Y)) : ℝ) * G
        ≤ (#((Icc 1 ⌊Y⌋₊).filter (fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ k * g)) : ℝ) * G := by
          gcongr
      _ ≤ (Cs * (⌊Y⌋₊ : ℝ) ^ ε * ((k * g : ℕ) : ℝ) ^ ε) * G := by gcongr
      _ ≤ Cs * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * G := by
          gcongr; exact Nat.floor_le hY0.le
  refine (sum_le_sum hd).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hD := hdiv g (by omega)
  have hZ1 : (1 : ℝ) ≤ Z := by
    rw [hZ]; have : (1 : ℝ) ≤ Y * k := by nlinarith
    have : (1 : ℝ) ≤ Y * k * g := by nlinarith
    nlinarith
  have hYk : (1 : ℝ) ≤ Y * k := by nlinarith
  have hYkg : (1 : ℝ) ≤ Y * k * g := by nlinarith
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
          Y ^ (3 * ε) * (k * g * N) ^ (3 * ε)) * (D₀ / (k * Y)) * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by
        rw [hG]; ring
    _ ≤ Cd * Cs * C₁ * Bw * (Z ^ ε * Z ^ ε * Z ^ ε * Z ^ ε * Z ^ (3 * ε) * Z ^ (3 * ε)) *
          (D₀ / (k * Y)) * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by
        gcongr
    _ = _ := by rw [hZe]

end Young.Hybrid
