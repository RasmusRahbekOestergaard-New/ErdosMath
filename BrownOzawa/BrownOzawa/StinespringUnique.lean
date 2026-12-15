import Mathlib

/-!
# Uniqueness of minimal Stinespring dilations (Brown–Ozawa, after Theorem 1.5.3)

Let `φ : A → 𝔹(H)` be completely positive, and let `(π₁, K₁, V₁)` and `(π₂, K₂, V₂)` be two
Stinespring dilations of `φ`, i.e. `φ(a) = V₁⋆ π₁(a) V₁ = V₂⋆ π₂(a) V₂`, which are *minimal*:
`π_i(A) V_i H` spans a dense subspace of `K_i`. Then there is a unitary `U : K₁ → K₂` with
`U V₁ = V₂` and `U π₁(a) = π₂(a) U`.

Only the equality `V₁⋆ π₁(a) V₁ = V₂⋆ π₂(a) V₂` is used, so `φ` does not appear in the statement.

The proof is the usual one. Both families `π_i(a) V_i ξ` have the same Gram matrix
`⟪π_i(a) V_i ξ, π_i(b) V_i η⟫ = ⟪ξ, V_i⋆ π_i(a⋆b) V_i η⟫`, so `π₁(a) V₁ ξ ↦ π₂(a) V₂ ξ` extends
to a linear isometry from the span, which is dense, and hence to all of `K₁`. Its range is closed
and contains a dense set, so it is onto.
-/

open scoped InnerProductSpace
open ContinuousLinearMap

noncomputable section

namespace BrownOzawa.StinespringUnique

universe u v w₁ w₂

variable {A : Type u} [CStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type w₁} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The linear map `Σ c_{a,ξ} δ_{(a,ξ)} ↦ Σ c_{a,ξ} π(a) V ξ`. -/
def T (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) : ((A × H) →₀ ℂ) →ₗ[ℂ] K :=
  Finsupp.linearCombination ℂ fun p : A × H => π p.1 (V p.2)

variable (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K)

omit [CompleteSpace H] in
lemma T_single (p : A × H) (c : ℂ) : T π V (Finsupp.single p c) = c • π p.1 (V p.2) := by
  simp [T]

omit [CompleteSpace H] in
lemma range_T : LinearMap.range (T π V) =
    Submodule.span ℂ (Set.range fun p : A × H => π p.1 (V p.2)) :=
  Finsupp.range_linearCombination ℂ

omit [CompleteSpace H] in
lemma denseRange_T (h : Dense (Submodule.span ℂ (Set.range fun p : A × H => π p.1 (V p.2)) :
    Set K)) : DenseRange (T π V) := by
  rw [DenseRange, ← LinearMap.coe_range, range_T]
  exact h

/-- The Gram matrix of the family `π(a) V ξ`. -/
lemma inner_rep_V (a b : A) (ξ η : H) :
    ⟪π a (V ξ), π b (V η)⟫_ℂ = ⟪ξ, (adjoint V ∘L π (star a * b) ∘L V) η⟫_ℂ := by
  rw [comp_apply, comp_apply, adjoint_inner_right, map_mul, ContinuousLinearMap.mul_def, comp_apply, map_star,
    star_eq_adjoint, adjoint_inner_right]

/-- **Extension of the multiplication**: `T(a ⋅ x) = π(a) T(x)`. -/
def lmul (a : A) : ((A × H) →₀ ℂ) →ₗ[ℂ] ((A × H) →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ fun p : A × H => (a * p.1, p.2)

omit [CompleteSpace H] in
lemma T_lmul (a : A) (x : (A × H) →₀ ℂ) : T π V (lmul a x) = π a (T π V x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p c =>
    simp [lmul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, T_single, map_smul,
      map_mul]

omit [CompleteSpace H] in
lemma T_single_one (ξ : H) : T π V (Finsupp.single (1, ξ) 1) = V ξ := by
  simp [T_single]

variable {K₂ : Type w₂} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
variable {π V} {π₂ : A →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)} {V₂ : H →L[ℂ] K₂}

lemma inner_T_eq (h : ∀ a, adjoint V ∘L π a ∘L V = adjoint V₂ ∘L π₂ a ∘L V₂)
    (x y : (A × H) →₀ ℂ) : ⟪T π₂ V₂ x, T π₂ V₂ y⟫_ℂ = ⟪T π V x, T π V y⟫_ℂ := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, inner_add_left, hx, hx']
  | single p c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, inner_add_right, hy, hy']
    | single q d =>
      simp only [T_single, inner_smul_left, inner_smul_right, inner_rep_V, h]

lemma norm_T_eq (h : ∀ a, adjoint V ∘L π a ∘L V = adjoint V₂ ∘L π₂ a ∘L V₂)
    (x : (A × H) →₀ ℂ) : ‖T π₂ V₂ x‖ = ‖T π V x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), @norm_sq_eq_re_inner ℂ,
    @norm_sq_eq_re_inner ℂ, inner_T_eq h]

variable (π V π₂ V₂) in
/-- The unitary `U : K₁ → K₂` with `U (π₁(a) V₁ ξ) = π₂(a) V₂ ξ`. -/
def unitary (h : ∀ a, adjoint V ∘L π a ∘L V = adjoint V₂ ∘L π₂ a ∘L V₂)
    (h₁ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π p.1 (V p.2)) : Set K))
    (h₂ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π₂ p.1 (V₂ p.2)) : Set K₂)) :
    K ≃ₗᵢ[ℂ] K₂ :=
  LinearIsometryEquiv.ofSurjective
    ((T π₂ V₂).extendOfIsometry (denseRange_T π V h₁) (norm_T_eq h)) <| by
    set U := (T π₂ V₂).extendOfIsometry (denseRange_T π V h₁) (norm_T_eq h)
    have hcl : IsClosed (Set.range U) := U.isometry.isClosedEmbedding.isClosed_range
    have hsub : Set.range (T π₂ V₂) ⊆ Set.range U := by
      rintro _ ⟨x, rfl⟩
      exact ⟨T π V x, LinearMap.extendOfIsometry_eq (T π₂ V₂) (denseRange_T π V h₁) (norm_T_eq h) x⟩
    rw [← Set.range_eq_univ, ← hcl.closure_eq, ← Set.univ_subset_iff,
      ← (denseRange_T π₂ V₂ h₂).closure_eq]
    exact closure_mono hsub

variable {h : ∀ a, adjoint V ∘L π a ∘L V = adjoint V₂ ∘L π₂ a ∘L V₂}
  {h₁ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π p.1 (V p.2)) : Set K)}
  {h₂ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π₂ p.1 (V₂ p.2)) : Set K₂)}

lemma unitary_T (x : (A × H) →₀ ℂ) : unitary π V π₂ V₂ h h₁ h₂ (T π V x) = T π₂ V₂ x :=
  LinearMap.extendOfIsometry_eq (T π₂ V₂) (denseRange_T π V h₁) (norm_T_eq h) x

lemma unitary_V (ξ : H) : unitary π V π₂ V₂ h h₁ h₂ (V ξ) = V₂ ξ := by
  rw [← T_single_one π V, unitary_T, T_single_one]

lemma unitary_rep (a : A) (w : K) :
    unitary π V π₂ V₂ h h₁ h₂ (π a w) = π₂ a (unitary π V π₂ V₂ h h₁ h₂ w) := by
  refine (denseRange_T π V h₁).induction_on (p := fun w =>
    unitary π V π₂ V₂ h h₁ h₂ (π a w) = π₂ a (unitary π V π₂ V₂ h h₁ h₂ w)) w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
  rw [← T_lmul, unitary_T, unitary_T, T_lmul]

end StinespringUnique

open StinespringUnique in
/-- **Uniqueness of minimal Stinespring dilations** (Brown–Ozawa, Section 1.5). If
`(π₁, K₁, V₁)` and `(π₂, K₂, V₂)` are minimal Stinespring dilations of the same map,
`V₁⋆ π₁(a) V₁ = V₂⋆ π₂(a) V₂` for all `a`, then there is a unitary `U : K₁ → K₂` with
`U V₁ = V₂` and `U π₁(a) = π₂(a) U` for all `a`. -/
theorem stinespring_unique
    {A : Type*} [CStarAlgebra A]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K₁ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    {K₂ : Type*} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (π₁ : A →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (V₁ : H →L[ℂ] K₁)
    (π₂ : A →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)) (V₂ : H →L[ℂ] K₂)
    (h : ∀ a, adjoint V₁ ∘L π₁ a ∘L V₁ = adjoint V₂ ∘L π₂ a ∘L V₂)
    (h₁ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π₁ p.1 (V₁ p.2)) : Set K₁))
    (h₂ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π₂ p.1 (V₂ p.2)) : Set K₂)) :
    ∃ U : K₁ ≃ₗᵢ[ℂ] K₂, (∀ ξ, U (V₁ ξ) = V₂ ξ) ∧ ∀ a w, U (π₁ a w) = π₂ a (U w) :=
  ⟨unitary π₁ V₁ π₂ V₂ h h₁ h₂, unitary_V, unitary_rep⟩

end BrownOzawa
