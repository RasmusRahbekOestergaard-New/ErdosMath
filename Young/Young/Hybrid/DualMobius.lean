/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.DualShift

/-!
# Möbius expansion of the Euler factors in the dual (Theorem 1.5, stage E)

`E(w) = ∏_{p | M} (1 - χ*(p) p^{-w}) = Σ_{t ⊆ {p | M}} (∏_{p ∈ t} -χ*(p)) g_t^{-w}`, `g_t = ∏_{p ∈ t} p`.
Expanding the numerator `E(s - iu) E'(s + iu)` of `R(s, u)` writes the dual factor `D` as a finite
combination of the numerator-free factors `D₀` at the shifted lengths `N / (g₁ g₂)`
(`dualFac_expand`). This is Young's `g`-variable, which lets each piece be truncated at its own
dual length.
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid

/-- `g_t = ∏_{p ∈ t} p`. -/
def primeProd (t : Finset ℕ) : ℕ := ∏ p ∈ t, p

theorem natCast_prod_cpow (t : Finset ℕ) (w : ℂ) :
    ∏ p ∈ t, (p : ℂ) ^ w = ((primeProd t : ℕ) : ℂ) ^ w := by
  unfold primeProd
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [prod_insert ha, prod_insert ha, ih, natMul_cpow]

theorem primeProd_pos {M : ℕ} {t : Finset ℕ} (ht : t ⊆ M.primeFactors) : 0 < primeProd t :=
  prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (ht hp)).pos

theorem eulerFac_expand {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) (w : ℂ) :
    eulerFac M χs w = ∑ t ∈ M.primeFactors.powerset,
      (∏ p ∈ t, -χs p) * ((primeProd t : ℕ) : ℂ) ^ (-w) := by
  unfold eulerFac
  have h := prod_add (fun p : ℕ ↦ -χs p * (p : ℂ) ^ (-w)) (fun _ ↦ (1 : ℂ)) M.primeFactors
  simp only [prod_const_one, mul_one] at h
  rw [show (∏ p ∈ M.primeFactors, (1 - χs p * (p : ℂ) ^ (-w))) =
      ∏ p ∈ M.primeFactors, (-χs p * (p : ℂ) ^ (-w) + 1) from
    prod_congr rfl fun p _ ↦ by ring, h]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [prod_mul_distrib, natCast_prod_cpow]

/-- The numerator-free dual factor `D₀(s) = N^s q^{1-2s} γ_{1-s}(u) L(2-2s, χ₀) / (E(1-s-iu) E'(1-s+iu))`. -/
noncomputable def dualFac0 (q M : ℕ) [NeZero M] (χs : DirichletCharacter ℂ q) (u N : ℝ) (s : ℂ) : ℂ :=
  (N : ℂ) ^ s * ((q : ℂ) ^ (1 - 2 * s) * gammaFac (1 - s) u) *
    DirichletCharacter.LFunctionTrivChar M (2 * (1 - s)) /
      (eulerFac M χs (1 - s - (u : ℂ) * I) * eulerFac M χs⁻¹ (1 - s + (u : ℂ) * I))

/-- The coefficient of the `(t₁, t₂)` piece. -/
noncomputable def mobCoef {q : ℕ} (χs : DirichletCharacter ℂ q) (u : ℝ) (t₁ t₂ : Finset ℕ) : ℂ :=
  (∏ p ∈ t₁, -χs p) * (∏ p ∈ t₂, -χs⁻¹ p) * ((primeProd t₁ : ℕ) : ℂ) ^ ((u : ℂ) * I) *
    ((primeProd t₂ : ℕ) : ℂ) ^ (-((u : ℂ) * I))

theorem norm_mobCoef_le {q : ℕ} (χs : DirichletCharacter ℂ q) (u : ℝ) {M : ℕ} {t₁ t₂ : Finset ℕ}
    (ht₁ : t₁ ⊆ M.primeFactors) (ht₂ : t₂ ⊆ M.primeFactors) :
    ‖mobCoef χs u t₁ t₂‖ ≤ 1 := by
  unfold mobCoef
  rw [norm_mul, norm_mul, norm_mul, norm_prod, norm_prod]
  have h1 : ‖((primeProd t₁ : ℕ) : ℂ) ^ ((u : ℂ) * I)‖ ≤ 1 := by
    rw [norm_natCast_cpow_of_pos (primeProd_pos ht₁)]; simp
  have h2 : ‖((primeProd t₂ : ℕ) : ℂ) ^ (-((u : ℂ) * I))‖ ≤ 1 := by
    rw [norm_natCast_cpow_of_pos (primeProd_pos ht₂)]; simp
  have p1 : ∏ p ∈ t₁, ‖-χs p‖ ≤ 1 :=
    prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun p _ ↦ by
      rw [norm_neg]; exact DirichletCharacter.norm_le_one _ _
  have p2 : ∏ p ∈ t₂, ‖-χs⁻¹ p‖ ≤ 1 :=
    prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun p _ ↦ by
      rw [norm_neg]; exact DirichletCharacter.norm_le_one _ _
  calc (∏ p ∈ t₁, ‖-χs p‖) * (∏ p ∈ t₂, ‖-χs⁻¹ p‖) *
        ‖((primeProd t₁ : ℕ) : ℂ) ^ ((u : ℂ) * I)‖ * ‖((primeProd t₂ : ℕ) : ℂ) ^ (-((u : ℂ) * I))‖
      ≤ 1 * 1 * 1 * 1 := by gcongr
    _ = 1 := by norm_num

/-- **The Möbius expansion of the dual factor.** -/
theorem dualFac_expand {q M : ℕ} [NeZero M] (χs : DirichletCharacter ℂ q) (u : ℝ) {N : ℝ}
    (hN : 0 < N) {s : ℂ} (hs : s.re < 1) :
    dualFac q M χs u N s = ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset,
      mobCoef χs u t₁ t₂ * dualFac0 q M χs u (N / (primeProd t₁ * primeProd t₂ : ℕ)) s := by
  have hden : eulerFac M χs (1 - s - (u : ℂ) * I) * eulerFac M χs⁻¹ (1 - s + (u : ℂ) * I) ≠ 0 :=
    mul_ne_zero (eulerFac_ne_zero M χs (by simp; linarith))
      (eulerFac_ne_zero M χs⁻¹ (by simp; linarith))
  unfold dualFac Rfac
  rw [eulerFac_expand M χs (s - (u : ℂ) * I), eulerFac_expand M χs⁻¹ (s + (u : ℂ) * I),
    sum_mul_sum]
  simp only [dualFac0, div_eq_mul_inv]
  rw [mul_comm ((N : ℂ) ^ s), mul_assoc, mul_assoc, sum_mul, sum_mul]
  refine sum_congr rfl fun t₁ ht₁ ↦ ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun t₂ ht₂ ↦ ?_
  have g1 := primeProd_pos (mem_powerset.1 ht₁)
  have g2 := primeProd_pos (mem_powerset.1 ht₂)
  have hg1 : ((primeProd t₁ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 g1.ne'
  have hg2 : ((primeProd t₂ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 g2.ne'
  have hNg : (((N / (primeProd t₁ * primeProd t₂ : ℕ) : ℝ)) : ℂ) ^ s *
      ((primeProd t₁ : ℕ) : ℂ) ^ s * ((primeProd t₂ : ℕ) : ℂ) ^ s = (N : ℂ) ^ s := by
    have hpos : (0 : ℝ) < (primeProd t₁ * primeProd t₂ : ℕ) := by
      exact_mod_cast Nat.mul_pos g1 g2
    rw [mul_assoc, ← natMul_cpow, ← ofReal_natCast,
      ← mul_cpow_ofReal_nonneg (by positivity) hpos.le, ← ofReal_mul, div_mul_cancel₀ _ hpos.ne']
  have c1 : ((primeProd t₁ : ℕ) : ℂ) ^ (-(s - (u : ℂ) * I)) =
      ((primeProd t₁ : ℕ) : ℂ) ^ ((u : ℂ) * I) * (((primeProd t₁ : ℕ) : ℂ) ^ s)⁻¹ := by
    rw [← cpow_neg, ← cpow_add _ _ hg1]; ring_nf
  have c2 : ((primeProd t₂ : ℕ) : ℂ) ^ (-(s + (u : ℂ) * I)) =
      ((primeProd t₂ : ℕ) : ℂ) ^ (-((u : ℂ) * I)) * (((primeProd t₂ : ℕ) : ℂ) ^ s)⁻¹ := by
    rw [← cpow_neg, ← cpow_add _ _ hg2]; ring_nf
  have hs1 : ((primeProd t₁ : ℕ) : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hg1)
  have hs2 : ((primeProd t₂ : ℕ) : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hg2)
  rw [c1, c2, ← hNg]
  unfold mobCoef
  simp only [div_eq_mul_inv]
  generalize ((primeProd t₁ : ℕ) : ℂ) ^ s = a at hs1 ⊢
  generalize ((primeProd t₂ : ℕ) : ℂ) ^ s = b at hs2 ⊢
  generalize (eulerFac M χs (1 - s - ↑u * I) * eulerFac M χs⁻¹ (1 - s + ↑u * I))⁻¹ = c
  generalize (((N * (((primeProd t₁ * primeProd t₂ : ℕ) : ℝ))⁻¹ : ℝ)) : ℂ) ^ s = d
  field_simp

/-- `D_H(s) = N^s H(s) q^{1-2s} γ_{1-s}(u) L(2 - 2s, χ₀)`. -/
noncomputable def dualFacH (q M : ℕ) [NeZero M] (H : ℂ → ℂ) (u N : ℝ) (s : ℂ) : ℂ :=
  (N : ℂ) ^ s * H s * ((q : ℂ) ^ (1 - 2 * s) * gammaFac (1 - s) u) *
    DirichletCharacter.LFunctionTrivChar M (2 * (1 - s))

/-- **Shifting a dual weight past `s = 1/2`**, for any factor `H` holomorphic on `Re s < 1` and
bounded on the strip. -/
theorem dual_shift_gen {q M : ℕ} [NeZero q] [NeZero M] {H : ℂ → ℂ}
    (hHd : DifferentiableOn ℂ H lowerHP) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {BH : ℝ}
    (hHb : ∀ s : ℂ, -ε ≤ s.re → s.re ≤ 1 - ε → ‖H s‖ ≤ BH) (u : ℝ) {N : ℝ}
    (hN : 0 < N) {x : ℕ} (hx : 0 < x) :
    (∫ t : ℝ, gwM (((-ε : ℝ) : ℂ) + t * I) *
        (dualFacH q M H u N (((-ε : ℝ) : ℂ) + t * I) *
          (x : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))))) =
      2 * Real.pi * (gwM ((1 / 2 : ℝ) : ℂ) * (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
          H (1 / 2) * (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2) +
        ∫ t : ℝ, gwM (((1 - ε : ℝ) : ℂ) + t * I) *
          (dualFacH q M H u N (((1 - ε : ℝ) : ℂ) + t * I) *
            (x : ℂ) ^ (-(1 - (((1 - ε : ℝ) : ℂ) + t * I)))) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hx0 : (x : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hx.ne'
  set X : ℝ := N * x with hXdef
  have hX : 0 < X := mul_pos hN hxR
  set L₀ := DirichletCharacter.LFunctionTrivChar M
  set L₁ := DirichletCharacter.LFunctionTrivChar₁ M with hL₁
  set Z : ℂ → ℂ := fun s ↦ (x : ℂ)⁻¹ * (H s * ((q : ℂ) ^ (1 - 2 * s) * gammaFac (1 - s) u)) *
    L₀ (2 * (1 - s)) with hZdef
  set E : ℂ → ℂ := fun s ↦ (x : ℂ)⁻¹ *
    (H s * ((q : ℂ) ^ (1 - 2 * s) * gammaFac (1 - s) u)) * (-(L₁ (2 * (1 - s))) / 2)
    with hEdef
  have key : ∀ s : ℂ, gwM s * (dualFacH q M H u N s * (x : ℂ) ^ (-(1 - s))) =
      gwM s * (X : ℂ) ^ s * Z s := by
    intro s
    have h1 : ((X : ℝ) : ℂ) ^ s = (N : ℂ) ^ s * (x : ℂ) ^ s := by
      rw [hXdef, ofReal_mul, mul_cpow_ofReal_nonneg hN.le hxR.le, ofReal_natCast]
    have h2 : (x : ℂ) ^ (-(1 - s)) = (x : ℂ) ^ s * (x : ℂ)⁻¹ := by
      rw [show -(1 - s) = s + (-1 : ℂ) by ring, cpow_add _ _ hx0, cpow_neg_one]
    rw [h1, h2]
    simp only [hZdef, dualFacH]
    ring
  simp only [key]
  have hZ : ∀ s ∈ lowerHP, s ≠ ((1 / 2 : ℝ) : ℂ) → Z s = (s - ((1 / 2 : ℝ) : ℂ))⁻¹ * E s + 0 := by
    intro s _ hs
    have h2 : 2 * (1 - s) ≠ 1 := fun h ↦ hs (by push_cast; linear_combination -h / 2)
    have hs' : s - ((1 / 2 : ℝ) : ℂ) ≠ 0 := sub_ne_zero.2 hs
    simp only [hZdef, hEdef, hL₁]
    dsimp only [DirichletCharacter.LFunctionTrivChar₁]
    rw [Function.update_of_ne h2, add_zero]
    field_simp
    push_cast
    ring
  have hE : DifferentiableOn ℂ E lowerHP := by
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
    have hL₁d : Differentiable ℂ L₁ := DirichletCharacter.differentiable_LFunctionTrivChar₁ M
    have hq' : Differentiable ℂ (fun s : ℂ ↦ (q : ℂ) ^ (1 - 2 * s)) := fun s ↦
      ((differentiableAt_const 1).sub (differentiableAt_id.const_mul 2)).const_cpow (Or.inl hq0)
    have hL' : Differentiable ℂ (fun s ↦ -(L₁ (2 * (1 - s))) / 2) := fun s ↦
      ((hL₁d _).comp s (by fun_prop)).neg.div_const 2
    exact ((differentiableOn_const _).mul (hHd.mul
      (hq'.differentiableOn.mul (differentiableOn_gammaFac_dual u)))).mul hL'.differentiableOn
  -- strip bound
  obtain ⟨Cg, hCg, hg⟩ := norm_gammaFac_strip hε hε2.le
  obtain ⟨CL, hCL, hL⟩ := norm_L0_strip M
  have hBH : 0 ≤ BH := le_trans (norm_nonneg _) (hHb (((-ε : ℝ)) : ℂ) (by simp) (by simp))
  have hbound : ∀ s : ℂ, -ε ≤ s.re → s.re ≤ 1 - ε → 1 ≤ |s.im| →
      ‖Z s‖ ≤ (BH * (q : ℝ) ^ (1 + 2 * ε) * (Cg * (1 + |u|) ^ 2) * CL) *
        (1 + |s.im|) ^ 4 := by
    intro s h1 h2 h3
    have hR : ‖H s‖ ≤ BH := hHb s h1 h2
    have hq : ‖(q : ℂ) ^ (1 - 2 * s)‖ ≤ (q : ℝ) ^ (1 + 2 * ε) := by
      rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q))]
      have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne q))
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by simp; linarith)
    have hxi : ‖(x : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hx)
    have hγ := hg s u (by linarith) h2
    have hL0 := hL s (by linarith) (by linarith) h3
    simp only [hZdef, norm_mul]
    have hy : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    calc ‖(x : ℂ)⁻¹‖ * (‖H s‖ * (‖(q : ℂ) ^ (1 - 2 * s)‖ * ‖gammaFac (1 - s) u‖)) *
          ‖L₀ (2 * (1 - s))‖
        ≤ 1 * (BH * ((q : ℝ) ^ (1 + 2 * ε) *
            (Cg * (1 + |u|) ^ 2 * (1 + |s.im|) ^ 2))) * (CL * (1 + |s.im|) ^ 2) := by
          gcongr
      _ = _ := by ring
  have hshift := gauss_shift (X := X) (σ₀ := -ε) (σ₁ := 1 - ε) (s₀ := 1 / 2) hX (by linarith)
    (by linarith) isOpen_lowerHP (fun s hs ↦ show s.re < 1 by linarith [hs.2]) hZ hE
    (differentiableOn_const 0) hbound
  rw [hshift]
  -- the residue
  have hres : L₁ (2 * (1 - 1 / 2)) = ∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹) := by
    rw [hL₁, show (2 : ℂ) * (1 - 1 / 2) = 1 by norm_num]
    dsimp only [DirichletCharacter.LFunctionTrivChar₁]
    rw [Function.update_self]
  have hγ : gammaFac (1 - 1 / 2) u = 1 := by
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]; exact gammaFac_half u
  have hsq := sqrt_mul_inv_eq hN hxR
  have hX2 : ((X : ℂ)) ^ (((1 / 2 : ℝ)) : ℂ) = (((N * x) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [hXdef, ofReal_cpow (by positivity)]
  have hNx : (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) = (((N / x) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by positivity)]
  have hEv : gwM ((1 / 2 : ℝ) : ℂ) * (X : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) * E ((1 / 2 : ℝ) : ℂ) =
      -(gwM ((1 / 2 : ℝ) : ℂ) * (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) *
        H (1 / 2) * (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2) := by
    rw [hX2, hNx, ← hsq]
    simp only [hEdef]
    have e : (((1 / 2 : ℝ)) : ℂ) = 1 / 2 := by push_cast; ring
    rw [e, hγ, hres, show (1 : ℂ) - 2 * (1 / 2) = 0 by norm_num, cpow_zero]
    push_cast
    ring
  rw [hEv]
  ring

/-- The reciprocal Euler factors `H₀(s) = (E(1-s-iu) E'(1-s+iu))⁻¹`. -/
noncomputable def H0 {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) (u : ℝ) (s : ℂ) : ℂ :=
  (eulerFac M χs (1 - s - (u : ℂ) * I) * eulerFac M χs⁻¹ (1 - s + (u : ℂ) * I))⁻¹

theorem dualFac0_eq {q M : ℕ} [NeZero M] (χs : DirichletCharacter ℂ q) (u N : ℝ) (s : ℂ) :
    dualFac0 q M χs u N s = dualFacH q M (H0 M χs u) u N s := by
  unfold dualFac0 dualFacH H0; rw [div_eq_mul_inv]; ring

theorem differentiableOn_H0 {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) (u : ℝ) :
    DifferentiableOn ℂ (H0 M χs u) lowerHP := by
  intro s hs
  have hs' : s.re < 1 := hs
  have d := differentiable_eulerFac M χs
  have d' := differentiable_eulerFac M χs⁻¹
  exact ((((d _).comp s ((differentiableAt_const _).sub differentiableAt_id |>.sub_const _)).mul
    ((d' _).comp s ((differentiableAt_const _).sub differentiableAt_id |>.add_const _))).inv
    (mul_ne_zero (eulerFac_ne_zero M χs (by simp; linarith))
      (eulerFac_ne_zero M χs⁻¹ (by simp; linarith)))).differentiableWithinAt

theorem norm_H0_le {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) (u : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {s : ℂ} (hs : s.re ≤ 1 - δ) :
    ‖H0 M χs u s‖ ≤ ((1 - (2 : ℝ) ^ (-δ)) ^ #M.primeFactors) ⁻¹ ^ 2 := by
  have hLb : 0 < (1 - (2 : ℝ) ^ (-δ)) ^ #M.primeFactors := pow_pos (by
    have : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith) _
  unfold H0
  rw [norm_inv, norm_mul, inv_pow, sq]
  have b1 := norm_eulerFac_ge' M χs hδ (w := 1 - s - (u : ℂ) * I) (by simp; linarith)
  have b2 := norm_eulerFac_ge' M χs⁻¹ hδ (w := 1 - s + (u : ℂ) * I) (by simp; linarith)
  exact inv_anti₀ (mul_pos hLb hLb) (mul_le_mul b1 b2 hLb.le (norm_nonneg _))

/-- **Shifting the numerator-free dual weight past `s = 1/2`.** -/
theorem dual_shift0 {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q) (u : ℝ) {N : ℝ}
    (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {x : ℕ} (hx : 0 < x) :
    (∫ t : ℝ, gwM (((-ε : ℝ) : ℂ) + t * I) *
        (dualFac0 q M χs u N (((-ε : ℝ) : ℂ) + t * I) *
          (x : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))))) =
      2 * Real.pi * (gwM ((1 / 2 : ℝ) : ℂ) * (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
          H0 M χs u (1 / 2) * (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2) +
        ∫ t : ℝ, gwM (((1 - ε : ℝ) : ℂ) + t * I) *
          (dualFac0 q M χs u N (((1 - ε : ℝ) : ℂ) + t * I) *
            (x : ℂ) ^ (-(1 - (((1 - ε : ℝ) : ℂ) + t * I)))) := by
  simp only [dualFac0_eq]
  exact dual_shift_gen (differentiableOn_H0 M χs u) hε hε2
    (fun s _ h2 ↦ norm_H0_le M χs u hε h2) u hN hx

end Young.Hybrid
