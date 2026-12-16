/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Prop53Regroup
import Young.Hybrid.DeltaSep

/-!
# Bilinear orthogonality (blueprint, Prop. 5.3, bounding the shifted integral)

Once the `δ`-factor is separated (`DeltaSep`), each piece of the shifted integral `S'_{≤Y}` is a
bilinear form `Σ_{x, y} 1[orth] A_x \bar{B_y} W(log(x₁y₂/(y₁x₂)))` with coefficients `A` and `B`
that depend on one pair each. This file turns such a form back into sums of `|Σ A λ|²`:

* `sum_lam1_bilin`: polarized orthogonality,
  `Σ_{ψ mod m} (Σ A λ_{ψ,t}) \bar{(Σ B λ_{ψ,t})} = φ(m) Σ_{x, y} 1[orth] A_x \bar B_y e^{itL}`.
* `norm_orth_bilin_le`: hence `φ(m) |Σ 1[orth] A \bar B e^{itL}| ≤ ½ Σ_ψ (|Σ Aλ|² + |Σ Bλ|²)`.
* `integral_w_mul_le`: the weight `w(|t|/T)` lives on `T/4 < |t| < 2T`, which is covered by the
  three dyadic ranges of heights `T/2`, `T` and `2T`.
* `norm_orth_wHat_le`: the `t`-integrated form, `φ(m) |Σ 1[orth] A \bar B W| ≤ B_w Σ_{U} ∫_U G`
  with `G = ½ Σ_ψ (|Σ Aλ|² + |Σ Bλ|²)`.
* `lam1_twist`: a primitive `χ` absorbed into the coefficients turns `λ_ψ` into `λ_{χψ}`, the
  form summed in `youngSum`.
* `norm_family_le`: summed over the primitive `χ` of modulus `q ∈ moduli R ℓ`, with weights
  `|κ_q| ≤ K`, the bilinear forms are at most `K B_w Σ_{U ∈ {T/2, T, 2T}} ½(Δ-form of A +
  Δ-form of A')` at `(R, ℓ, U, N)`. This is the Cauchy–Schwarz step of Prop. 5.3: no gcd
  parametrisation is needed.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

open scoped Classical in
/-- **Polarized orthogonality**: `Σ_{ψ mod m} (Σ A λ_{ψ,t}) \bar{(Σ B λ_{ψ,t})}` is
`φ(m) Σ_{x, y} 1[orth] A_x \bar B_y e^{itL(x, y)}`. -/
theorem sum_lam1_bilin {m : ℕ} [NeZero m] (N t : ℝ) (A B : ℕ × ℕ → ℂ) :
    ∑ ψ : DirichletCharacter ℂ m, (∑ x ∈ pairs N, A x * lam1 ψ t x) *
        conj (∑ y ∈ pairs N, B y * lam1 ψ t y) =
      (m.totient : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
        if orthCond m x y then
          A x * conj (B y) * Complex.exp ((t * logRatio x y : ℝ) * Complex.I)
        else 0 := by
  classical
  simp_rw [map_sum, sum_mul_sum, map_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y hy ↦ ?_
  obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
  have e : ∀ ψ : DirichletCharacter ℂ m,
      A x * lam1 ψ t x * (conj (B y) * conj (lam1 ψ t y)) =
        (A x * conj (B y) * Complex.exp ((t * logRatio x y : ℝ) * Complex.I)) *
          (ψ (x.1 * y.2 : ℕ) * conj (ψ (y.1 * x.2 : ℕ))) := by
    intro ψ
    have := lam1_mul_conj ψ t hx1 hx2 hy1 hy2
    calc A x * lam1 ψ t x * (conj (B y) * conj (lam1 ψ t y))
        = A x * conj (B y) * (lam1 ψ t x * conj (lam1 ψ t y)) := by ring
      _ = _ := by rw [this, logRatio]; ring
  simp_rw [e]
  rw [← mul_sum, sum_char_mul_conj (m := m) (x.1 * y.2) (y.1 * x.2)]
  unfold orthCond
  split_ifs <;> ring

open scoped Classical in
/-- `φ(m) |Σ_{x,y} 1[orth] A_x \bar B_y e^{itL}| ≤ ½ Σ_ψ (|Σ A λ_ψ|² + |Σ B λ_ψ|²)`. -/
theorem norm_orth_bilin_le {m : ℕ} [NeZero m] (N t : ℝ) (A B : ℕ × ℕ → ℂ) :
    (m.totient : ℝ) * ‖∑ x ∈ pairs N, ∑ y ∈ pairs N,
        if orthCond m x y then
          A x * conj (B y) * Complex.exp ((t * logRatio x y : ℝ) * Complex.I)
        else 0‖ ≤
      (∑ ψ : DirichletCharacter ℂ m, ‖∑ x ∈ pairs N, A x * lam1 ψ t x‖ ^ 2 +
        ∑ ψ : DirichletCharacter ℂ m, ‖∑ x ∈ pairs N, B x * lam1 ψ t x‖ ^ 2) / 2 := by
  have h := congrArg norm (sum_lam1_bilin (m := m) N t A B)
  rw [norm_mul, Complex.norm_natCast] at h
  rw [← h, ← sum_add_distrib, sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ψ _ ↦ ?_)
  rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖∑ x ∈ pairs N, A x * lam1 ψ t x‖ - ‖∑ x ∈ pairs N, B x * lam1 ψ t x‖)]

theorem measurableSet_dyadic (T : ℝ) : MeasurableSet (dyadic T) :=
  (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)

/-- `∫ w(|t|/T) G ≤ B (∫_{dyadic T/2} G + ∫_{dyadic T} G + ∫_{dyadic 2T} G)` for `G ≥ 0`,
when `w ≤ B`. -/
theorem integral_w_mul_le (w : YWeight) {T B : ℝ} (hT : 0 < T) (hB : ∀ x, w.w x ≤ B)
    {G : ℝ → ℝ} (hG : Continuous G) (hG0 : ∀ t, 0 ≤ G t) :
    ∫ t, w.w (|t| / T) * G t ≤
      B * ((∫ t in dyadic (T / 2), G t) + (∫ t in dyadic T, G t) +
        ∫ t in dyadic (2 * T), G t) := by
  have hB0 : 0 ≤ B := (w.nonneg 0).trans (hB 0)
  have hI : ∀ U, Integrable ((dyadic U).indicator G) := fun U ↦
    (integrable_indicator_iff (measurableSet_dyadic U)).2 (integrableOn_dyadic hG U)
  have hL : Integrable fun t ↦ w.w (|t| / T) * G t := by
    refine ((w.continuous.comp (continuous_abs.div_const T)).mul hG).integrable_of_hasCompactSupport
      ?_
    refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * T)) (b := 2 * T)) fun t ht ↦ ?_
    have h : 2 * T ≤ |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h' | h'
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [w_abs_div_eq_zero w hT h]
  have e : (∫ t in dyadic (T / 2), G t) + (∫ t in dyadic T, G t) + (∫ t in dyadic (2 * T), G t) =
      ∫ t, ((dyadic (T / 2)).indicator G t + (dyadic T).indicator G t +
        (dyadic (2 * T)).indicator G t) := by
    have h1 := integral_add (hI (T / 2)) (hI T)
    have h2 := integral_add (f := fun t ↦ (dyadic (T / 2)).indicator G t + (dyadic T).indicator G t)
      ((hI (T / 2)).add (hI T)) (hI (2 * T))
    beta_reduce at h2
    rw [h2, h1, integral_indicator (measurableSet_dyadic _),
      integral_indicator (measurableSet_dyadic _), integral_indicator (measurableSet_dyadic _)]
  rw [e, ← integral_const_mul]
  refine integral_mono hL ((((hI _).add (hI _)).add (hI _)).const_mul B) fun t ↦ ?_
  have hi : ∀ U, 0 ≤ (dyadic U).indicator G t := fun U ↦ Set.indicator_nonneg (fun t _ ↦ hG0 t) t
  by_cases hw : w.w (|t| / T) = 0
  · rw [hw, zero_mul]; exact mul_nonneg hB0 (add_nonneg (add_nonneg (hi _) (hi _)) (hi _))
  obtain ⟨h1, h2⟩ := w.supp _ hw
  rw [lt_div_iff₀ hT] at h1
  rw [div_lt_iff₀ hT] at h2
  have hle : w.w (|t| / T) * G t ≤ B * G t := mul_le_mul_of_nonneg_right (hB _) (hG0 t)
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ hB0)
  rcases le_total |t| (T / 2) with h3 | h3
  · have : t ∈ dyadic (T / 2) := ⟨by linarith, h3⟩
    rw [Set.indicator_of_mem this]; linarith [hi T, hi (2 * T)]
  rcases le_total |t| T with h4 | h4
  · have : t ∈ dyadic T := ⟨h3, h4⟩
    rw [Set.indicator_of_mem this]; linarith [hi (T / 2), hi (2 * T)]
  · have : t ∈ dyadic (2 * T) := ⟨by linarith, h2.le⟩
    rw [Set.indicator_of_mem this]; linarith [hi T, hi (T / 2)]

/-- The orthogonality integrand `Σ_ψ |Σ A λ_{ψ,t}|²`. -/
noncomputable def orthG (m : ℕ) (N : ℝ) (A : ℕ × ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ ψ : DirichletCharacter ℂ m, ‖∑ x ∈ pairs N, A x * lam1 ψ t x‖ ^ 2

theorem continuous_orthG (m : ℕ) (N : ℝ) (A : ℕ × ℕ → ℂ) : Continuous (orthG m N A) := by
  unfold orthG
  exact continuous_finsetSum _ fun ψ _ ↦
    ((continuous_finsetSum _ fun p _ ↦ continuous_const.mul (continuous_lam1 ψ p)).norm.pow 2)

theorem orthG_nonneg (m : ℕ) (N : ℝ) (A : ℕ × ℕ → ℂ) (t : ℝ) : 0 ≤ orthG m N A t := by
  unfold orthG; positivity

open scoped Classical in
/-- **The `t`-integrated bilinear bound**: with `G = ½ (orthG A + orthG B)`,
`φ(m) |Σ_{x,y} 1[orth] A_x \bar B_y W_T(L)| ≤ B (∫_{T/2} G + ∫_T G + ∫_{2T} G)`. -/
theorem norm_orth_wHat_le (w : YWeight) {T B : ℝ} (hT : 0 < T) (hB : ∀ x, w.w x ≤ B)
    {m : ℕ} [NeZero m] (N : ℝ) (A A' : ℕ × ℕ → ℂ) :
    (m.totient : ℝ) * ‖∑ x ∈ pairs N, ∑ y ∈ pairs N,
        if orthCond m x y then A x * conj (A' y) * wHat w T (logRatio x y) else 0‖ ≤
      B * ((∫ t in dyadic (T / 2), (orthG m N A t + orthG m N A' t) / 2) +
        (∫ t in dyadic T, (orthG m N A t + orthG m N A' t) / 2) +
        ∫ t in dyadic (2 * T), (orthG m N A t + orthG m N A' t) / 2) := by
  classical
  set E : ℝ → ℂ := fun t ↦ ∑ x ∈ pairs N, ∑ y ∈ pairs N,
    if orthCond m x y then
      A x * conj (A' y) * Complex.exp ((t * logRatio x y : ℝ) * Complex.I)
    else 0 with hE
  have hint : ∀ x y : ℕ × ℕ, Integrable fun t : ℝ ↦ (w.w (|t| / T) : ℂ) *
      (if orthCond m x y then
        A x * conj (A' y) * Complex.exp ((t * logRatio x y : ℝ) * Complex.I) else 0) := by
    intro x y
    split_ifs
    · refine ((integrable_wHat_integrand w hT (logRatio x y)).const_mul (A x * conj (A' y))).congr
        (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only; ring
    · simp
  have hS : (∑ x ∈ pairs N, ∑ y ∈ pairs N,
        if orthCond m x y then A x * conj (A' y) * wHat w T (logRatio x y) else 0) =
      ∫ t, (w.w (|t| / T) : ℂ) * E t := by
    simp_rw [hE, mul_sum]
    rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint x y]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [integral_finsetSum _ fun y _ ↦ hint x y]
    refine sum_congr rfl fun y _ ↦ ?_
    split_ifs
    · unfold wHat
      rw [← integral_const_mul]
      congr 1; ext t; ring
    · simp
  have hG : Continuous fun t ↦ (orthG m N A t + orthG m N A' t) / 2 :=
    ((continuous_orthG m N A).add (continuous_orthG m N A')).div_const 2
  have hφ : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos m)
  have hpt : ∀ t, (m.totient : ℝ) * ‖(w.w (|t| / T) : ℂ) * E t‖ ≤
      w.w (|t| / T) * ((orthG m N A t + orthG m N A' t) / 2) := by
    intro t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w.nonneg _)]
    have := norm_orth_bilin_le (m := m) N t A A'
    calc (m.totient : ℝ) * (w.w (|t| / T) * ‖E t‖) = w.w (|t| / T) * ((m.totient : ℝ) * ‖E t‖) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (w.nonneg _)
  rw [hS]
  calc (m.totient : ℝ) * ‖∫ t, (w.w (|t| / T) : ℂ) * E t‖
      ≤ (m.totient : ℝ) * ∫ t, ‖(w.w (|t| / T) : ℂ) * E t‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hφ.le
    _ = ∫ t, (m.totient : ℝ) * ‖(w.w (|t| / T) : ℂ) * E t‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ t, w.w (|t| / T) * ((orthG m N A t + orthG m N A' t) / 2) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t ↦ by positivity) ?_
          (Filter.Eventually.of_forall hpt)
        refine ((w.continuous.comp (continuous_abs.div_const T)).mul hG).integrable_of_hasCompactSupport
          ?_
        refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * T)) (b := 2 * T)) fun t ht ↦ ?_
        have h : 2 * T ≤ |t| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with h' | h'
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        simp [w_abs_div_eq_zero w hT h]
    _ ≤ _ := integral_w_mul_le w hT hB hG fun t ↦
        div_nonneg (add_nonneg (orthG_nonneg _ _ _ _) (orthG_nonneg _ _ _ _)) zero_le_two

/-- A character `χ` absorbed into the coefficients: `A_x χ(a) \bar χ(b) λ_ψ(x) = A_x λ_{χψ}(x)`. -/
theorem lam1_twist {q m : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ m) (t : ℝ)
    (A : ℕ × ℕ → ℂ) (x : ℕ × ℕ) :
    A x * (χ x.1 * conj (χ x.2)) * lam1 ψ t x = A x * lam χ ψ t x := by
  unfold lam lam1
  rw [map_mul]
  ring

/-- The `χ`-twisted coefficients `A_x χ(a) \bar χ(b)`. -/
noncomputable def twist (A : ℕ × ℕ → ℂ) (x : Σ j : ℕ, DirichletCharacter ℂ j) (u : ℕ × ℕ) : ℂ :=
  A u * (x.2 u.1 * conj (x.2 u.2))

open scoped Classical in
/-- The primitive characters of modulus `q ∈ moduli R ℓ`, as one index set. -/
noncomputable def primFam (R : ℝ) (ℓ : ℕ) : Finset (Σ j : ℕ, DirichletCharacter ℂ j) :=
  (moduli R ℓ).sigma fun q ↦ (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)

theorem sum_orthG_twist (R : ℝ) (ℓ : ℕ) (N : ℝ) (A : ℕ × ℕ → ℂ) (t : ℝ) :
    ∑ x ∈ primFam R ℓ, orthG ℓ N (twist A x) t = famG allΘ R ℓ N A t := by
  classical
  unfold primFam famG
  rw [sum_sigma]
  refine sum_congr rfl fun q _ ↦ sum_congr rfl fun χ _ ↦ ?_
  unfold orthG
  refine sum_congr rfl fun θ _ ↦ ?_
  congr 2
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [twist, lamΘ]
  rw [if_pos (show allΘ ℓ θ from trivial)]
  exact lam1_twist χ θ t A p

/-- `∫_U Σ_x ½(orthG(Aχ) + orthG(A'χ)) = ½(youngSum A + youngSum A')`. -/
theorem integral_sum_orthG (R : ℝ) (ℓ : ℕ) (U N : ℝ) (A A' : ℕ × ℕ → ℂ) :
    ∑ x ∈ primFam R ℓ, ∫ t in dyadic U,
        (orthG ℓ N (twist A x) t + orthG ℓ N (twist A' x) t) / 2 =
      (youngSum allΘ R ℓ U N A + youngSum allΘ R ℓ U N A') / 2 := by
  have hc : ∀ x, Continuous fun t ↦ (orthG ℓ N (twist A x) t + orthG ℓ N (twist A' x) t) / 2 :=
    fun x ↦ ((continuous_orthG _ _ _).add (continuous_orthG _ _ _)).div_const 2
  rw [← integral_finsetSum _ fun x _ ↦ integrableOn_dyadic (hc x) U]
  simp_rw [← sum_div, sum_add_distrib, sum_orthG_twist]
  rw [integral_div, integral_add (integrableOn_dyadic (continuous_famG _ _ _ _) U)
    (integrableOn_dyadic (continuous_famG _ _ _ _) U)]
  rfl

open scoped Classical in
/-- **The bilinear family bound**: for `|κ_c| ≤ K` and `w ≤ B`,
`φ(ℓ) |Σ_{q ∈ moduli R ℓ} Σ*_χ κ_q Σ_{x, y} 1[orth mod ℓ] A_xχ \bar{A'_yχ} W_T(L)|` is at most
`K B Σ_{U ∈ {T/2, T, 2T}} ½(Δ-form of A + Δ-form of A')` at `(R, ℓ, U, N)`. -/
theorem norm_family_le (w : YWeight) {T B : ℝ} (hT : 0 < T) (hB : ∀ x, w.w x ≤ B) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (R N : ℝ) (κ : ℕ → ℂ) {K : ℝ} (hκ : ∀ c, ‖κ c‖ ≤ K) (A A' : ℕ × ℕ → ℂ) :
    (ℓ.totient : ℝ) * ‖∑ x ∈ primFam R ℓ, κ x.1 * ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHat w T (logRatio u v)
        else 0‖ ≤
      K * B * ((youngSum allΘ R ℓ (T / 2) N A + youngSum allΘ R ℓ (T / 2) N A') / 2 +
        (youngSum allΘ R ℓ T N A + youngSum allΘ R ℓ T N A') / 2 +
        (youngSum allΘ R ℓ (2 * T) N A + youngSum allΘ R ℓ (2 * T) N A') / 2) := by
  have : NeZero ℓ := ⟨by omega⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans (hκ 0)
  have hφ : (0 : ℝ) ≤ ℓ.totient := Nat.cast_nonneg _
  rw [← integral_sum_orthG, ← integral_sum_orthG, ← integral_sum_orthG, ← sum_add_distrib,
    ← sum_add_distrib, mul_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hφ).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [norm_mul]
  have h := norm_orth_wHat_le w hT hB (m := ℓ) N (twist A x) (twist A' x)
  calc (ℓ.totient : ℝ) * (‖κ x.1‖ * _) = ‖κ x.1‖ * ((ℓ.totient : ℝ) * _) := by ring
    _ ≤ K * (B * _) := mul_le_mul (hκ _) h (by positivity) hK
    _ = _ := by ring

end Young.Hybrid
