/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.MainDiag
import Young.Hybrid.SInftyNear
import Young.Hybrid.Prop53Final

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

end Young.Hybrid
