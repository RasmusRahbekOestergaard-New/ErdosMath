/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.MonoN

/-!
# Duality for Young's quadratic form

`Δ(Q, k, T, N)` is also the norm of the dual form (Young's (1.4)):
`∑_{(a,b)} |∑_{q,χ,θ} ∫ β_{q,χ,θ}(t) λ_{χθ,t}(a,b) dt|² ≤ Δ ∑_{q,χ,θ} ∫ |β_{q,χ,θ}|²`.
We take `β` continuous in `t`, which is enough for both directions
(`dualBound_of_youngBound`, `youngBound_of_dualBound`).
-/

open Finset MeasureTheory

namespace Young.Hybrid

/-- Sums over the family `q ∈ moduli Q k`, `χ` primitive mod `q`, `θ` mod `k`. -/
noncomputable def fam {M : Type*} [AddCommMonoid M] (Qs : Finset ℕ) (k : ℕ)
    (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → M) : M := by
  classical
  exact ∑ q ∈ Qs, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∑ θ : DirichletCharacter ℂ k, f q χ θ

section fam

variable {Qs : Finset ℕ} {k : ℕ}

theorem fam_le {f g : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ}
    (h : ∀ q χ θ, f q χ θ ≤ g q χ θ) : fam Qs k f ≤ fam Qs k g := by
  unfold fam
  exact sum_le_sum fun q _ ↦ sum_le_sum fun χ _ ↦ sum_le_sum fun θ _ ↦ h q χ θ

theorem fam_nonneg {f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ}
    (h : ∀ q χ θ, 0 ≤ f q χ θ) : 0 ≤ fam Qs k f := by
  unfold fam
  exact sum_nonneg fun q _ ↦ sum_nonneg fun χ _ ↦ sum_nonneg fun θ _ ↦ h q χ θ

theorem fam_add {M : Type*} [AddCommMonoid M]
    (f g : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → M) :
    fam Qs k (fun q χ θ ↦ f q χ θ + g q χ θ) = fam Qs k f + fam Qs k g := by
  unfold fam; simp only [sum_add_distrib]

theorem mul_fam {R : Type*} [NonUnitalNonAssocSemiring R] (c : R)
    (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → R) :
    c * fam Qs k f = fam Qs k (fun q χ θ ↦ c * f q χ θ) := by
  unfold fam; simp only [mul_sum]

theorem fam_mul {R : Type*} [NonUnitalNonAssocSemiring R] (c : R)
    (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → R) :
    fam Qs k f * c = fam Qs k (fun q χ θ ↦ f q χ θ * c) := by
  unfold fam; simp only [sum_mul]

theorem norm_fam_le (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℂ) :
    ‖fam Qs k f‖ ≤ fam Qs k (fun q χ θ ↦ ‖f q χ θ‖) := by
  unfold fam
  refine (norm_sum_le _ _).trans (sum_le_sum fun q _ ↦ ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ ↦ ?_)
  exact norm_sum_le _ _

theorem sum_fam {M : Type*} [AddCommMonoid M] {ι : Type*} (s : Finset ι)
    (f : ι → (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → M) :
    ∑ i ∈ s, fam Qs k (f i) = fam Qs k (fun q χ θ ↦ ∑ i ∈ s, f i q χ θ) := by
  unfold fam
  rw [sum_comm]; refine sum_congr rfl fun q _ ↦ ?_
  rw [sum_comm]; refine sum_congr rfl fun χ _ ↦ ?_
  rw [sum_comm]

theorem integral_fam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ}
    (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ → E)
    (hf : ∀ q χ θ, Integrable (f q χ θ) μ) :
    ∫ t, fam Qs k (fun q χ θ ↦ f q χ θ t) ∂μ = fam Qs k (fun q χ θ ↦ ∫ t, f q χ θ t ∂μ) := by
  classical
  unfold fam
  rw [integral_finsetSum _ fun q _ ↦ integrable_finsetSum _ fun χ _ ↦
    integrable_finsetSum _ fun θ _ ↦ hf q χ θ]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [integral_finsetSum _ fun χ _ ↦ integrable_finsetSum _ fun θ _ ↦ hf q χ θ]
  refine sum_congr rfl fun χ _ ↦ ?_
  rw [integral_finsetSum _ fun θ _ ↦ hf q χ θ]

theorem integrable_fam {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ → E)
    (hf : ∀ q χ θ, Integrable (f q χ θ) μ) :
    Integrable (fun t ↦ fam Qs k (fun q χ θ ↦ f q χ θ t)) μ := by
  classical
  unfold fam
  exact integrable_finsetSum _ fun q _ ↦ integrable_finsetSum _ fun χ _ ↦
    integrable_finsetSum _ fun θ _ ↦ hf q χ θ

end fam

theorem integrableOn_dyadic' {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f)
    (T : ℝ) : IntegrableOn f (dyadic T) :=
  hf.integrableOn_Icc.mono_set (dyadic_subset T)

/-- A kernel `Λ_{q,χ,θ}(t, x)`, e.g. `λ_{χθ,t}(x)`. -/
abbrev Kern (k : ℕ) := (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ → ℕ × ℕ → ℂ

/-- Coefficients `β_{q,χ,θ}(t)`. -/
abbrev Coef (k : ℕ) := (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ → ℂ

/-- Young's kernel `λ_{χθ,t}(x)`. -/
noncomputable def lamK (Θ : ThetaSel) (k : ℕ) : Kern k := fun _ χ θ t x ↦ lamΘ Θ χ θ t x

theorem continuous_lamK (Θ : ThetaSel) (k : ℕ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (θ : DirichletCharacter ℂ k) (x : ℕ × ℕ) : Continuous fun t ↦ lamK Θ k q χ θ t x :=
  continuous_lamΘ Θ χ θ x

variable {k : ℕ}

/-- The sum `∑_{(a,b)} α_{a,b} Λ(t, (a,b))`. -/
noncomputable def primalSum (N : ℝ) (α : ℕ × ℕ → ℂ) (Λ : Kern k) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k) (t : ℝ) : ℂ :=
  ∑ x ∈ pairs N, α x * Λ q χ θ t x

theorem continuous_primalSum (N : ℝ) (α : ℕ × ℕ → ℂ) {Λ : Kern k}
    (hΛ : ∀ q χ θ x, Continuous fun t ↦ Λ q χ θ t x) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (θ : DirichletCharacter ℂ k) : Continuous (primalSum N α Λ q χ θ) := by
  unfold primalSum
  exact continuous_finsetSum _ fun x _ ↦ continuous_const.mul (hΛ q χ θ x)

/-- The primal quadratic form for the moduli `Qs` and the kernel `Λ`. -/
noncomputable def genSum (Qs : Finset ℕ) (k : ℕ) (T N : ℝ) (Λ : Kern k) (α : ℕ × ℕ → ℂ) : ℝ :=
  fam Qs k (fun q χ θ ↦ ∫ t in dyadic T, ‖primalSum N α Λ q χ θ t‖ ^ 2)

/-- The primal bound for the moduli `Qs` and the kernel `Λ`. -/
def GenBound (Qs : Finset ℕ) (k : ℕ) (T N : ℝ) (Λ : Kern k) (D : ℝ) : Prop :=
  ∀ α : ℕ × ℕ → ℂ, genSum Qs k T N Λ α ≤ D * ∑ x ∈ pairs N, ‖α x‖ ^ 2

theorem genSum_nonneg (Qs : Finset ℕ) (T N : ℝ) (Λ : Kern k) (α : ℕ × ℕ → ℂ) :
    0 ≤ genSum Qs k T N Λ α :=
  fam_nonneg fun _ _ _ ↦ setIntegral_nonneg_of_ae_restrict
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)

theorem youngSum_eq_genSum (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) :
    youngSum Θ Q k T N α = genSum (moduli Q k) k T N (lamK Θ k) α := by
  unfold genSum
  rw [← integral_fam (μ := volume.restrict (dyadic T))
    (fun q χ θ t ↦ ‖primalSum N α (lamK Θ k) q χ θ t‖ ^ 2)
    fun q χ θ ↦ integrableOn_dyadic'
      (show Continuous fun t ↦ ‖primalSum N α (lamK Θ k) q χ θ t‖ ^ 2 from
        (continuous_primalSum N α (continuous_lamK Θ k) q χ θ).norm.pow 2) T]
  rfl

theorem youngBound_iff {Θ : ThetaSel} {Q : ℝ} {T N D : ℝ} :
    YoungBound Θ Q k T N D ↔ GenBound (moduli Q k) k T N (lamK Θ k) D := by
  unfold YoungBound GenBound
  simp only [youngSum_eq_genSum]

/-- The dual vector `∑_{q,χ,θ} ∫ β_{q,χ,θ}(t) Λ_{q,χ,θ}(t, x) dt`. -/
noncomputable def dualVec (Qs : Finset ℕ) (k : ℕ) (T : ℝ) (Λ : Kern k) (β : Coef k)
    (x : ℕ × ℕ) : ℂ :=
  fam Qs k (fun q χ θ ↦ ∫ t in dyadic T, β q χ θ t * Λ q χ θ t x)

/-- `∑_{q,χ,θ} ∫ |β_{q,χ,θ}|²`. -/
noncomputable def betaNormSq (Qs : Finset ℕ) (k : ℕ) (T : ℝ) (β : Coef k) : ℝ :=
  fam Qs k (fun q χ θ ↦ ∫ t in dyadic T, ‖β q χ θ t‖ ^ 2)

theorem betaNormSq_nonneg (Qs : Finset ℕ) (T : ℝ) (β : Coef k) : 0 ≤ betaNormSq Qs k T β :=
  fam_nonneg fun _ _ _ ↦ setIntegral_nonneg_of_ae_restrict
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- The dual bound, for continuous `β`. -/
def DualBound (Qs : Finset ℕ) (k : ℕ) (T N : ℝ) (Λ : Kern k) (D : ℝ) : Prop :=
  ∀ β : Coef k, (∀ q χ θ, Continuous (β q χ θ)) →
    ∑ x ∈ pairs N, ‖dualVec Qs k T Λ β x‖ ^ 2 ≤ D * betaNormSq Qs k T β

/-- The bilinear identity `∑_x α_x (dual β)_x = ∑_{q,χ,θ} ∫ β (primal α)`. -/
theorem sum_mul_dualVec (Qs : Finset ℕ) (T N : ℝ) {Λ : Kern k}
    (hΛ : ∀ q χ θ x, Continuous fun t ↦ Λ q χ θ t x) (α : ℕ × ℕ → ℂ) (β : Coef k)
    (hβ : ∀ q χ θ, Continuous (β q χ θ)) :
    ∑ x ∈ pairs N, α x * dualVec Qs k T Λ β x =
      fam Qs k (fun q χ θ ↦ ∫ t in dyadic T, β q χ θ t * primalSum N α Λ q χ θ t) := by
  unfold dualVec
  simp_rw [mul_fam]
  rw [sum_fam]
  unfold fam
  refine sum_congr rfl fun q _ ↦ sum_congr rfl fun χ _ ↦ sum_congr rfl fun θ _ ↦ ?_
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun x _ ↦ (integrableOn_dyadic'
    (show Continuous fun t ↦ α x * (β q χ θ t * Λ q χ θ t x) from
      continuous_const.mul ((hβ q χ θ).mul (hΛ q χ θ x))) T)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [primalSum, mul_sum]
  exact sum_congr rfl fun x _ ↦ by ring

/-- `2|uv| ≤ c|u|² + |v|²/c`. -/
theorem two_mul_le_amgm {c u v : ℝ} (hc : 0 < c) : 2 * (u * v) ≤ c * u ^ 2 + v ^ 2 / c := by
  have : 0 ≤ (c * u - v) ^ 2 / c := by positivity
  have e : (c * u - v) ^ 2 / c = c * u ^ 2 + v ^ 2 / c - 2 * (u * v) := by
    field_simp; ring
  linarith

/-- Cauchy–Schwarz in the form `2|∑∫ β S| ≤ c ∑∫|β|² + (1/c) ∑∫|S|²`. -/
theorem two_norm_fam_le (Qs : Finset ℕ) (T : ℝ) (β S : Coef k)
    (hβ : ∀ q χ θ, Continuous (β q χ θ)) (hS : ∀ q χ θ, Continuous (S q χ θ)) {c : ℝ}
    (hc : 0 < c) :
    2 * ‖fam Qs k (fun q χ θ ↦ ∫ t in dyadic T, β q χ θ t * S q χ θ t)‖ ≤
      c * fam Qs k (fun q χ θ ↦ ∫ t in dyadic T, ‖β q χ θ t‖ ^ 2) +
        fam Qs k (fun q χ θ ↦ ∫ t in dyadic T, ‖S q χ θ t‖ ^ 2) / c := by
  rw [mul_fam, div_eq_mul_inv, fam_mul, ← fam_add]
  refine (mul_le_mul_of_nonneg_left (norm_fam_le _) (by norm_num)).trans ?_
  rw [mul_fam]
  refine fam_le fun q χ θ ↦ ?_
  have i1 := integrableOn_dyadic'
    (show Continuous fun t ↦ ‖β q χ θ t‖ ^ 2 from (hβ q χ θ).norm.pow 2) T
  have i2 := integrableOn_dyadic'
    (show Continuous fun t ↦ ‖S q χ θ t‖ ^ 2 from (hS q χ θ).norm.pow 2) T
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num)).trans ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_mul_const, ← integral_add
    (i1.const_mul _) (i2.mul_const _)]
  refine integral_mono (((hβ q χ θ).mul (hS q χ θ)).norm.integrableOn_Icc.mono_set
    (dyadic_subset T) |>.const_mul _) ((i1.const_mul _).add (i2.mul_const _)) fun t ↦ ?_
  simp only [norm_mul]
  have := two_mul_le_amgm (u := ‖β q χ θ t‖) (v := ‖S q χ θ t‖) hc
  rw [div_eq_mul_inv] at this
  exact this

/-- From `2X ≤ cA + D X / c` for all `c > 0` (with `X, A ≥ 0`), conclude `X ≤ D A`. -/
theorem le_of_amgm {X A D : ℝ} (hX : 0 ≤ X) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (h : ∀ c > 0, 2 * X ≤ c * A + D * X / c) : X ≤ D * A := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := ε / (A + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have h1 := h (D + δ) (by positivity)
  have h2 : D * X / (D + δ) ≤ X := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h3 : δ * A ≤ ε := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  nlinarith

variable {Qs : Finset ℕ} {T N D : ℝ} {Λ : Kern k}

/-- **Duality, primal ⇒ dual.** -/
theorem dualBound_of_genBound (hΛ : ∀ q χ θ x, Continuous fun t ↦ Λ q χ θ t x) (hD : 0 ≤ D)
    (h : GenBound Qs k T N Λ D) : DualBound Qs k T N Λ D := by
  intro β hβ
  set B := dualVec Qs k T Λ β
  set α : ℕ × ℕ → ℂ := fun x ↦ (starRingEnd ℂ) (B x)
  have hX : ∑ x ∈ pairs N, α x * B x = ((∑ x ∈ pairs N, ‖B x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact sum_congr rfl fun x _ ↦ by simp only [α]; rw [Complex.conj_mul']
  have hαn : ∑ x ∈ pairs N, ‖α x‖ ^ 2 = ∑ x ∈ pairs N, ‖B x‖ ^ 2 := by
    simp only [α, Complex.norm_conj]
  refine le_of_amgm (sum_nonneg fun _ _ ↦ sq_nonneg _) (betaNormSq_nonneg _ _ _) hD
    fun c hc ↦ ?_
  have key := two_norm_fam_le Qs T β (primalSum N α Λ) hβ
    (continuous_primalSum N α hΛ) hc
  rw [← sum_mul_dualVec Qs T N hΛ α β hβ, hX, Complex.norm_real, Real.norm_of_nonneg
    (sum_nonneg fun _ _ ↦ sq_nonneg _)] at key
  have hY := h α
  rw [hαn] at hY
  have : genSum Qs k T N Λ α / c ≤ (D * ∑ x ∈ pairs N, ‖B x‖ ^ 2) / c :=
    div_le_div_of_nonneg_right hY hc.le
  unfold betaNormSq
  unfold genSum at this
  linarith

/-- **Duality, dual ⇒ primal.** -/
theorem genBound_of_dualBound (hΛ : ∀ q χ θ x, Continuous fun t ↦ Λ q χ θ t x) (hD : 0 ≤ D)
    (h : DualBound Qs k T N Λ D) : GenBound Qs k T N Λ D := by
  intro α
  set β : Coef k := fun q χ θ t ↦ (starRingEnd ℂ) (primalSum N α Λ q χ θ t)
  have hβ : ∀ q χ θ, Continuous (β q χ θ) := fun q χ θ ↦
    Complex.continuous_conj.comp (continuous_primalSum N α hΛ q χ θ)
  set B := dualVec Qs k T Λ β
  have hYc : ∑ x ∈ pairs N, α x * B x = ((genSum Qs k T N Λ α : ℝ) : ℂ) := by
    rw [sum_mul_dualVec Qs T N hΛ α β hβ]
    unfold genSum fam
    push_cast
    refine sum_congr rfl fun q _ ↦ sum_congr rfl fun χ _ ↦ sum_congr rfl fun θ _ ↦ ?_
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [β]
    rw [Complex.conj_mul']
    push_cast; rfl
  have hβn : betaNormSq Qs k T β = genSum Qs k T N Λ α := by
    unfold betaNormSq genSum; simp only [β, Complex.norm_conj]
  have hY0 := genSum_nonneg Qs T N Λ α
  refine le_of_amgm hY0 (sum_nonneg fun _ _ ↦ sq_nonneg _) hD fun c hc ↦ ?_
  have hB := h β hβ
  rw [hβn] at hB
  have h1 : 2 * genSum Qs k T N Λ α ≤ ∑ x ∈ pairs N, 2 * (‖α x‖ * ‖B x‖) := by
    have := norm_sum_le (pairs N) (fun x ↦ α x * B x)
    rw [hYc, Complex.norm_real, Real.norm_of_nonneg hY0] at this
    rw [← mul_sum]; simp only [norm_mul] at this; linarith
  have h2 : ∑ x ∈ pairs N, 2 * (‖α x‖ * ‖B x‖) ≤
      c * ∑ x ∈ pairs N, ‖α x‖ ^ 2 + (∑ x ∈ pairs N, ‖B x‖ ^ 2) / c := by
    rw [mul_sum, sum_div, ← sum_add_distrib]
    exact sum_le_sum fun x _ ↦ two_mul_le_amgm hc
  have h3 : (∑ x ∈ pairs N, ‖B x‖ ^ 2) / c ≤ D * genSum Qs k T N Λ α / c :=
    div_le_div_of_nonneg_right hB hc.le
  linarith

end Young.Hybrid
