/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SInftyMainShift
import Young.Hybrid.Prop53Shift

/-!
# The shifted part of `O₊` as one line integral (blueprint, Prop. 5.5, Step 8)

On `s = ε + iy` the shifted integrand of one `(r₀, χ*)` term is `Φ(y) L(y)` with
`Φ(y) = w̃^♯(s) ζ(s) P(s)` (`phiLine (wDual w)`) and the bounded factor
`L(y) = X^{s−1} ν_c(s) δ_{KM}(s)` (`lineInf`). Pulling the finite sums inside, the whole shifted part
of `O₊` is `(1/2π) ∫ Φ(y) H_∞(y) dy` (`shiftTotal_eq`), where `H_∞(y)` is a finite sum. Its bound,
uniform in `y` up to a power of `1 + |y|`, is the content of the remaining steps.
-/

open Finset ArithmeticFunction Complex MeasureTheory
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid

/-- The bounded factor `X^{s−1} ν_c(s) δ_d^{(c)}(s)` on the line `s = ε + iy`. -/
noncomputable def lineInf (X ε : ℝ) (c d : ℕ) (y : ℝ) : ℂ :=
  (X : ℂ) ^ ((ε : ℂ) + y * I - 1) * nuFac c (ε + y * I) * deltaFac c d (ε + y * I)

theorem norm_lineInf_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 0 < X → ∀ c d : ℕ, c ≠ 0 → d ≠ 0 → ∀ y : ℝ,
      ‖lineInf X ε c d y‖ ≤ X ^ (ε - 1) * K * (c : ℝ) ^ ε * (d : ℝ) ^ ε := by
  obtain ⟨K₁, hK₁, h₁⟩ := norm_nuFac_le hε
  obtain ⟨K₂, hK₂, h₂⟩ := norm_deltaFac_le hε
  refine ⟨K₁ * K₂, by positivity, fun X hX c d hc hd y ↦ ?_⟩
  unfold lineInf
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hX]
  have hre : ((ε : ℂ) + y * I - 1).re = ε - 1 := by simp
  have hs : ε ≤ ((ε : ℂ) + y * I).re := by simp
  rw [hre]
  have e1 := h₁ c hc _ hs
  have e2 := h₂ c d hd _ hs
  calc X ^ (ε - 1) * ‖nuFac c (ε + y * I)‖ * ‖deltaFac c d (ε + y * I)‖
      ≤ X ^ (ε - 1) * (K₁ * (c : ℝ) ^ ε) * (K₂ * (d : ℝ) ^ ε) := by gcongr
    _ = X ^ (ε - 1) * (K₁ * K₂) * (c : ℝ) ^ ε * (d : ℝ) ^ ε := by ring

theorem continuous_lineInf {ε : ℝ} (hε : 0 < ε) {X : ℝ} (hX : 0 < X) (c d : ℕ) :
    Continuous (lineInf X ε c d) := by
  have hl : Continuous fun y : ℝ ↦ (ε : ℂ) + y * I := by fun_prop
  have hre : ∀ y : ℝ, 0 < ((ε : ℂ) + y * I).re := fun y ↦ by simpa using hε
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  unfold lineInf
  refine ((Continuous.const_cpow (hl.sub continuous_const) (Or.inl ?_)).continuousAt.mul ?_).mul ?_
  · exact_mod_cast hX.ne'
  · exact ContinuousAt.comp (f := fun y : ℝ ↦ (ε : ℂ) + y * I) (x := y)
      (differentiableAt_nuFac c (hre y)).continuousAt hl.continuousAt
  · exact ContinuousAt.comp (f := fun y : ℝ ↦ (ε : ℂ) + y * I) (x := y)
      (differentiableAt_deltaFac c d (hre y)).continuousAt hl.continuousAt

theorem integrable_phiLine_mul_lineInf (w : YWeight) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {X : ℝ} (hX : 0 < X) {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0) :
    Integrable fun y ↦ phiLine (wDual w) ε y * lineInf X ε c d y := by
  obtain ⟨K, -, hK⟩ := norm_lineInf_le hε
  exact (integrable_phiLine (wDual w) hε hε1).mul_bdd
    (continuous_lineInf hε hX c d).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ hK X hX c d hc hd y)

/-! ### Finite sums through the integral -/

theorem integrable_mul_sum {ι : Type*} (Φ : ℝ → ℂ) (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, Integrable fun t ↦ Φ t * f i t) :
    Integrable fun t ↦ Φ t * ∑ i ∈ s, f i t := by
  simp_rw [mul_sum]
  exact integrable_finsetSum s h

theorem integral_mul_sum {ι : Type*} (Φ : ℝ → ℂ) (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, Integrable fun t ↦ Φ t * f i t) :
    ∫ t, Φ t * ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t, Φ t * f i t := by
  simp_rw [mul_sum]
  exact integral_finsetSum s h

theorem integrable_mul_const_mul (Φ f : ℝ → ℂ) (a : ℂ) (h : Integrable fun t ↦ Φ t * f t) :
    Integrable fun t ↦ Φ t * (a * f t) := by
  have := h.const_mul a
  refine this.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only; ring

theorem integral_mul_const_mul (Φ f : ℝ → ℂ) (a : ℂ) :
    ∫ t, Φ t * (a * f t) = a * ∫ t, Φ t * f t := by
  rw [← integral_const_mul]
  congr 1; funext t; ring

theorem integrable_mul_ite (Φ f : ℝ → ℂ) (P : Prop) [Decidable P]
    (h : P → Integrable fun t ↦ Φ t * f t) :
    Integrable fun t ↦ Φ t * (if P then f t else 0) := by
  split_ifs with hP
  · exact h hP
  · simp

theorem integral_mul_ite (Φ f : ℝ → ℂ) (P : Prop) [Decidable P] :
    ∫ t, Φ t * (if P then f t else 0) = if P then ∫ t, Φ t * f t else 0 := by
  split_ifs <;> simp

/-! ### The `r`-sum, the `O₊` summand and the total -/

open scoped Classical in
/-- The `y`-integrand of the shifted `r`-sum, without `Φ`. -/
noncomputable def hrShift (Q ε : ℝ) (k g d B J m₁ m₂ : ℕ) (y : ℝ) : ℂ :=
  ∑ j ∈ range (J + 2), ∑ r₀ ∈ Icc 1 B, ∑ x ∈ allPrim B,
    if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ Nat.Coprime x.1 (k * g * (m₁ * m₂)) ∧
        ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
      indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) *
        (omega0 (2 * ((m₁ - m₂ : ℕ) : ℝ) / 2 ^ j) : ℂ) *
        ((x.1.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ)) *
        lineInf (2 * (((m₁ - m₂ : ℕ) : ℝ) / (k * r₀ * x.1 * Q))) ε x.1 (k * g * (m₁ * m₂)) y
    else 0

open scoped Classical in
theorem integrable_hrShift (w : YWeight) {Q ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {k g d B J m₁ m₂ : ℕ} (hk : k ≠ 0) (hg : g ≠ 0) (hm : m₂ < m₁) (hm₂ : 0 < m₂) :
    Integrable fun y ↦ phiLine (wDual w) ε y * hrShift Q ε k g d B J m₁ m₂ y := by
  unfold hrShift
  refine integrable_mul_sum _ _ _ fun j _ ↦ integrable_mul_sum _ _ _ fun r₀ hr₀ ↦
    integrable_mul_sum _ _ _ fun x hx ↦ integrable_mul_ite _ _ _ fun _ ↦ ?_
  refine integrable_mul_const_mul _ _ _ ?_
  have hr₀0 : r₀ ≠ 0 := by have := (mem_Icc.1 hr₀).1; omega
  have hx0 : x.1 ≠ 0 := by have := (mem_allPrim.1 hx).1.1; omega
  have hD : (0 : ℝ) < ((m₁ - m₂ : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hr₀' : (0 : ℝ) < r₀ := by exact_mod_cast Nat.pos_of_ne_zero hr₀0
  have hx' : (0 : ℝ) < x.1 := by exact_mod_cast Nat.pos_of_ne_zero hx0
  exact integrable_phiLine_mul_lineInf w hε hε1 (by positivity) hx0
    (mul_ne_zero (mul_ne_zero hk hg) (mul_ne_zero (by omega) (by omega)))

open scoped Classical in
theorem rShift_eq (w : YWeight) {Q ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {k g d B J m₁ m₂ : ℕ} (hk : k ≠ 0) (hg : g ≠ 0) (hm : m₂ < m₁) (hm₂ : 0 < m₂) :
    rShift w Q ε k g d B J m₁ m₂ =
      1 / (2 * Real.pi) * ∫ y, phiLine (wDual w) ε y * hrShift Q ε k g d B J m₁ m₂ y := by
  unfold hrShift rShift
  have hD : (0 : ℝ) < ((m₁ - m₂ : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hdM : k * g * (m₁ * m₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hk hg) (mul_ne_zero (by omega) (by omega))
  have hint : ∀ r₀ ∈ Icc 1 B, ∀ x ∈ allPrim B, Integrable fun y ↦ phiLine (wDual w) ε y *
      lineInf (2 * (((m₁ - m₂ : ℕ) : ℝ) / (k * r₀ * x.1 * Q))) ε x.1 (k * g * (m₁ * m₂)) y := by
    intro r₀ hr₀ x hx
    have hr₀0 : r₀ ≠ 0 := by have := (mem_Icc.1 hr₀).1; omega
    have hx0 : x.1 ≠ 0 := by have := (mem_allPrim.1 hx).1.1; omega
    have hr₀' : (0 : ℝ) < r₀ := by exact_mod_cast Nat.pos_of_ne_zero hr₀0
    have hx' : (0 : ℝ) < x.1 := by exact_mod_cast Nat.pos_of_ne_zero hx0
    exact integrable_phiLine_mul_lineInf w hε hε1 (by positivity) hx0 hdM
  rw [integral_mul_sum _ _ _ fun j _ ↦ integrable_mul_sum _ _ _ fun r₀ hr₀ ↦
    integrable_mul_sum _ _ _ fun x hx ↦ integrable_mul_ite _ _ _ fun _ ↦
      integrable_mul_const_mul _ _ _ (hint r₀ hr₀ x hx), mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_sum _ _ _ fun r₀ hr₀ ↦ integrable_mul_sum _ _ _ fun x hx ↦
    integrable_mul_ite _ _ _ fun _ ↦ integrable_mul_const_mul _ _ _ (hint r₀ hr₀ x hx), mul_sum]
  refine sum_congr rfl fun r₀ hr₀ ↦ ?_
  rw [integral_mul_sum _ _ _ fun x hx ↦ integrable_mul_ite _ _ _ fun _ ↦
    integrable_mul_const_mul _ _ _ (hint r₀ hr₀ x hx), mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [integral_mul_ite]
  split_ifs
  · rw [integral_mul_const_mul]
    have e : (∫ y : ℝ, mellinW (wDual w) (ε + y * I) *
        ((2 * (((m₁ - m₂ : ℕ) : ℝ) / (k * r₀ * x.1 * Q)) : ℝ) : ℂ) ^ (ε + y * I - 1) *
        zCont x.1 (k * g * (m₁ * m₂)) (ε + y * I)) = ∫ y, phiLine (wDual w) ε y *
          lineInf (2 * (((m₁ - m₂ : ℕ) : ℝ) / (k * r₀ * x.1 * Q))) ε x.1
            (k * g * (m₁ * m₂)) y := by
      congr 1; funext y
      simp only [phiLine, lineInf, zCont]
      ring
    rw [e]
    ring
  · ring

open scoped Classical in
/-- The `y`-integrand of the shifted part of the `O₊` summand, without `Φ`. -/
noncomputable def hInfF (w : YWeight) (Q T ε : ℝ) (k B J : ℕ) (α : ℕ × ℕ → ℂ) (g₁ g₂ : ℕ)
    (x y : ℕ × ℕ) (t : ℝ) : ℂ :=
  if mTwo g₁ g₂ x y < mOne g₁ g₂ x y then
    α x * conj (α y) * wHat w T (Real.log (mOne g₁ g₂ x y) - Real.log (mTwo g₁ g₂ x y)) *
      ∑ d ∈ (g₁ * g₂).divisors, (μ d : ℂ) *
        hrShift Q ε k (g₁ * g₂) d B J (mOne g₁ g₂ x y) (mTwo g₁ g₂ x y) t
  else 0

open scoped Classical in
theorem integrable_hInfF (w : YWeight) {Q T ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {k B J : ℕ} (hk : k ≠ 0) (α : ℕ × ℕ → ℂ) {g₁ g₂ : ℕ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    {x y : ℕ × ℕ} (hm₂ : 0 < mTwo g₁ g₂ x y) :
    Integrable fun t ↦ phiLine (wDual w) ε t * hInfF w Q T ε k B J α g₁ g₂ x y t := by
  unfold hInfF
  refine integrable_mul_ite _ _ _ fun hm ↦ integrable_mul_const_mul _ _ _ ?_
  exact integrable_mul_sum _ _ _ fun d _ ↦ integrable_mul_const_mul _ _ _
    (integrable_hrShift w hQ hε hε1 hk (mul_ne_zero hg₁ hg₂) hm hm₂)

open scoped Classical in
theorem shiftInfF_eq (w : YWeight) {Q T ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {k B J : ℕ} (hk : k ≠ 0) (α : ℕ × ℕ → ℂ) {g₁ g₂ : ℕ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    {x y : ℕ × ℕ} (hm₂ : 0 < mTwo g₁ g₂ x y) :
    shiftInfF w Q T ε k B J α g₁ g₂ x y =
      1 / (2 * Real.pi) * ∫ t, phiLine (wDual w) ε t * hInfF w Q T ε k B J α g₁ g₂ x y t := by
  unfold shiftInfF hInfF
  rw [integral_mul_ite]
  split_ifs with hm
  · rw [integral_mul_const_mul, integral_mul_sum _ _ _ fun d _ ↦ integrable_mul_const_mul _ _ _
      (integrable_hrShift w hQ hε hε1 hk (mul_ne_zero hg₁ hg₂) hm hm₂), mul_sum, mul_sum,
      mul_sum]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [integral_mul_const_mul, rShift_eq w hQ hε hε1 hk (mul_ne_zero hg₁ hg₂) hm hm₂]
    ring
  · ring

open scoped Classical in
/-- The `y`-integrand `H_∞(y)` of the whole shifted part of `O₊`, without `Φ`. -/
noncomputable def hTot (w : YWeight) (Q T N ε : ℝ) (k B J : ℕ) (α : ℕ × ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
    (μ e₁ : ℂ) * (μ e₂ : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then
        hInfF w Q T ε k B J α g₁ g₂ x y t else 0

theorem mTwo_pos_of_dvd {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N)
    {g₁ g₂ e₁ e₂ : ℕ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) (h₁ : g₁ * e₁ ∣ y.1) (h₂ : g₂ * e₂ ∣ x.2) :
    0 < mTwo g₁ g₂ x y := by
  obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
  unfold mTwo
  exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hy1 ((Dvd.intro e₁ rfl).trans h₁))
    (Nat.pos_of_ne_zero hg₁)) (Nat.div_pos (Nat.le_of_dvd hx2 ((Dvd.intro e₂ rfl).trans h₂))
    (Nat.pos_of_ne_zero hg₂))

open scoped Classical in
/-- **The shifted part of `O₊` as one line integral**: it equals `(1/2π) ∫ Φ(y) H_∞(y) dy`. -/
theorem shiftTotal_eq (w : YWeight) {Q T N ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {k B J : ℕ} (hk : k ≠ 0) (α : ℕ × ℕ → ℂ) :
    (∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
        (μ e₁ : ℂ) * (μ e₂ : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then
            shiftInfF w Q T ε k B J α g₁ g₂ x y else 0) =
      1 / (2 * Real.pi) * ∫ t, phiLine (wDual w) ε t * hTot w Q T N ε k B J α t := by
  have hint : ∀ g₁ ∈ Icc 1 ⌊N⌋₊, ∀ g₂ ∈ Icc 1 ⌊N⌋₊, ∀ e₁ e₂ : ℕ, ∀ x ∈ pairs N, ∀ y ∈ pairs N,
      Integrable fun t ↦ phiLine (wDual w) ε t *
        (if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then
          hInfF w Q T ε k B J α g₁ g₂ x y t else 0) := by
    intro g₁ hg₁ g₂ hg₂ e₁ e₂ x hx y hy
    refine integrable_mul_ite _ _ _ fun h ↦ ?_
    have hg₁0 : g₁ ≠ 0 := by have := (mem_Icc.1 hg₁).1; omega
    have hg₂0 : g₂ ≠ 0 := by have := (mem_Icc.1 hg₂).1; omega
    exact integrable_hInfF w hQ hε hε1 hk α hg₁0 hg₂0
      (mTwo_pos_of_dvd hx hy hg₁0 hg₂0 h.2.1 h.2.2.1)
  unfold hTot
  rw [integral_mul_sum _ _ _ fun g₁ hg₁ ↦ integrable_mul_sum _ _ _ fun g₂ hg₂ ↦
    integrable_mul_sum _ _ _ fun e₁ _ ↦ integrable_mul_sum _ _ _ fun e₂ _ ↦
      integrable_mul_const_mul _ _ _ (integrable_mul_sum _ _ _ fun x hx ↦
        integrable_mul_sum _ _ _ fun y hy ↦ hint g₁ hg₁ g₂ hg₂ e₁ e₂ x hx y hy), mul_sum]
  refine sum_congr rfl fun g₁ hg₁ ↦ ?_
  rw [integral_mul_sum _ _ _ fun g₂ hg₂ ↦
    integrable_mul_sum _ _ _ fun e₁ _ ↦ integrable_mul_sum _ _ _ fun e₂ _ ↦
      integrable_mul_const_mul _ _ _ (integrable_mul_sum _ _ _ fun x hx ↦
        integrable_mul_sum _ _ _ fun y hy ↦ hint g₁ hg₁ g₂ hg₂ e₁ e₂ x hx y hy), mul_sum]
  refine sum_congr rfl fun g₂ hg₂ ↦ ?_
  rw [integral_mul_sum _ _ _ fun e₁ _ ↦ integrable_mul_sum _ _ _ fun e₂ _ ↦
      integrable_mul_const_mul _ _ _ (integrable_mul_sum _ _ _ fun x hx ↦
        integrable_mul_sum _ _ _ fun y hy ↦ hint g₁ hg₁ g₂ hg₂ e₁ e₂ x hx y hy), mul_sum]
  refine sum_congr rfl fun e₁ _ ↦ ?_
  rw [integral_mul_sum _ _ _ fun e₂ _ ↦
      integrable_mul_const_mul _ _ _ (integrable_mul_sum _ _ _ fun x hx ↦
        integrable_mul_sum _ _ _ fun y hy ↦ hint g₁ hg₁ g₂ hg₂ e₁ e₂ x hx y hy), mul_sum]
  refine sum_congr rfl fun e₂ _ ↦ ?_
  rw [integral_mul_const_mul, integral_mul_sum _ _ _ fun x hx ↦
    integrable_mul_sum _ _ _ fun y hy ↦ hint g₁ hg₁ g₂ hg₂ e₁ e₂ x hx y hy]
  simp only [mul_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [integral_finsetSum _ fun y hy ↦ hint g₁ hg₁ g₂ hg₂ e₁ e₂ x hx y hy]
  simp only [mul_sum]
  refine sum_congr rfl fun y hy ↦ ?_
  rw [integral_mul_ite]
  split_ifs with h
  · have hg₁0 : g₁ ≠ 0 := by have := (mem_Icc.1 hg₁).1; omega
    have hg₂0 : g₂ ≠ 0 := by have := (mem_Icc.1 hg₂).1; omega
    rw [shiftInfF_eq w hQ hε hε1 hk α hg₁0 hg₂0 (mTwo_pos_of_dvd hx hy hg₁0 hg₂0 h.2.1 h.2.2.1)]
    ring
  · ring

end Young.Hybrid
