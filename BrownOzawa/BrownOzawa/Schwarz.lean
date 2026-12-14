import BrownOzawa.Stinespring

/-!
# The Schwarz inequality and multiplicative domains (Brown–Ozawa, Proposition 1.5.7)

Let `φ : A → 𝔹(H)` be a contractive completely positive (c.c.p.) map on a unital C⋆-algebra.

* `BrownOzawa.schwarz`: `φ(a)⋆ φ(a) ≤ φ(a⋆ a)` (the Schwarz inequality).
* `BrownOzawa.map_mul_left_of_eq`, `BrownOzawa.map_mul_right_of_eq`: the bimodule property. If
  `φ(a⋆a) = φ(a)⋆φ(a)` then `φ(ba) = φ(b)φ(a)` for every `b`, and if `φ(aa⋆) = φ(a)φ(a)⋆` then
  `φ(ab) = φ(a)φ(b)`.
* `BrownOzawa.multiplicativeDomain`: the multiplicative domain
  `A_φ = {a | φ(a⋆a) = φ(a)⋆φ(a) ∧ φ(aa⋆) = φ(a)φ(a)⋆}` is a C⋆-subalgebra of `A` (a closed
  non-unital ⋆-subalgebra), on which `φ` is multiplicative (Definition 1.5.8).

The book states the result for `φ : A → B` with `B` any C⋆-algebra, and reduces to `B ⊆ 𝔹(H)`
through a faithful representation. Here `B = 𝔹(H)`. Contractivity is assumed in the form
`‖φ 1‖ ≤ 1`, which is equivalent by `norm_toContinuousLinearMap`.

The proof follows the book: with the Stinespring dilation `(π, K, V)`, `‖V‖ ≤ 1` and
`φ(a⋆a) - φ(a)⋆φ(a) = (π(a)V)⋆ (1 - VV⋆) (π(a)V)`.
-/

open scoped ComplexOrder InnerProductSpace CStarAlgebra
open ContinuousLinearMap

noncomputable section

namespace BrownOzawa

/-! ### Two facts about contractions -/

section Contraction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- If `‖S‖ ≤ 1` then `1 - S S⋆ ≥ 0`. -/
lemma isPositive_one_sub_comp_adjoint (S : E →L[ℂ] F) (hS : ‖S‖ ≤ 1) :
    (1 - S ∘L adjoint S).IsPositive := by
  refine isPositive_def'.mpr ⟨?_, fun x => ?_⟩
  · exact (IsSelfAdjoint.one _).sub (isPositive_self_comp_adjoint S).isSelfAdjoint
  · have h1 : ‖adjoint S x‖ ≤ ‖x‖ := by
      calc ‖adjoint S x‖ ≤ ‖adjoint S‖ * ‖x‖ := le_opNorm _ _
        _ ≤ 1 * ‖x‖ := by rw [LinearIsometryEquiv.norm_map]; gcongr
        _ = ‖x‖ := one_mul _
    have h2 : (1 - S ∘L adjoint S).reApplyInnerSelf x = ‖x‖ ^ 2 - ‖adjoint S x‖ ^ 2 := by
      rw [reApplyInnerSelf, sub_apply, IsOneApplyEqSelf.one_apply_eq_self, comp_apply, inner_sub_left,
        ← adjoint_inner_right, map_sub, @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ]
    rw [h2]
    nlinarith [norm_nonneg (adjoint S x)]

/-- A positive operator `P` with `P - P² ≥ 0` satisfies `‖P y‖² ≤ re ⟪P y, y⟫`. -/
lemma norm_apply_sq_le_of_sub_sq {P : F →L[ℂ] F} (hP : P.IsPositive)
    (hPP : (P - P ∘L P).IsPositive) (y : F) :
    ‖P y‖ ^ 2 ≤ RCLike.re ⟪P y, y⟫_ℂ := by
  have h := hPP.re_inner_nonneg_left y
  have hs : ⟪P y, P y⟫_ℂ = ⟪P (P y), y⟫_ℂ := by
    rw [← hP.isSelfAdjoint.isSymmetric.apply_clm]
  rw [sub_apply, comp_apply, inner_sub_left, map_sub, ← hs] at h
  rw [@norm_sq_eq_re_inner ℂ]
  linarith

end Contraction

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (φ : A →CP (H →L[ℂ] H))

lemma norm_stinespringV_le (hφ : ‖φ 1‖ ≤ 1) : ‖stinespringV φ‖ ≤ 1 := by
  have h := norm_stinespringV_sq φ
  nlinarith [norm_nonneg (stinespringV φ)]

/-- The defect `φ(b a) - φ(b) φ(a) = V⋆ π(b) (1 - VV⋆) π(a) V`. -/
lemma map_mul_sub_eq (a b : A) :
    φ (b * a) - φ b * φ a = adjoint (stinespringV φ) ∘L stinespringRep φ b ∘L
      (1 - stinespringV φ ∘L adjoint (stinespringV φ)) ∘L stinespringRep φ a ∘L stinespringV φ := by
  rw [map_eq_adjoint_comp φ (b * a), map_eq_adjoint_comp φ b, map_eq_adjoint_comp φ a, map_mul]
  ext x
  simp

lemma map_star_eq (a : A) :
    star (φ a) = adjoint (stinespringV φ) ∘L stinespringRep φ (star a) ∘L stinespringV φ := by
  rw [← map_star, map_eq_adjoint_comp]

/-- **Schwarz inequality** (Proposition 1.5.7 (1)): `φ(a)⋆ φ(a) ≤ φ(a⋆ a)` for a c.c.p. map. -/
theorem schwarz (hφ : ‖φ 1‖ ≤ 1) (a : A) : star (φ a) * φ a ≤ φ (star a * a) := by
  rw [le_def, ← map_star, map_mul_sub_eq, map_star, star_eq_adjoint]
  have := (isPositive_one_sub_comp_adjoint _ (norm_stinespringV_le φ hφ)).adjoint_conj
    (stinespringRep φ a ∘L stinespringV φ)
  convert this using 1
  rw [adjoint_comp]
  ext x
  simp

/-- `P = 1 - VV⋆` satisfies `P - P² ≥ 0`. -/
lemma isPositive_defect_sub_sq (hφ : ‖φ 1‖ ≤ 1) :
    let P := 1 - stinespringV φ ∘L adjoint (stinespringV φ)
    (P - P ∘L P).IsPositive := by
  intro P
  have hV := norm_stinespringV_le φ hφ
  have h := (isPositive_one_sub_comp_adjoint (adjoint (stinespringV φ))
    (by rwa [LinearIsometryEquiv.norm_map])).conj_adjoint (stinespringV φ)
  convert h using 1
  simp only [P, adjoint_adjoint]
  ext x
  simp only [sub_apply, comp_apply, IsOneApplyEqSelf.one_apply_eq_self, map_sub]
  abel

/-- **Bimodule property** (Proposition 1.5.7 (2)), left version: if `φ(a⋆a) = φ(a)⋆φ(a)` then
`φ(b a) = φ(b) φ(a)` for every `b`. -/
theorem map_mul_left_of_eq (hφ : ‖φ 1‖ ≤ 1) {a : A}
    (ha : φ (star a * a) = star (φ a) * φ a) (b : A) : φ (b * a) = φ b * φ a := by
  set V := stinespringV φ
  set P := 1 - V ∘L adjoint V
  set D := stinespringRep φ a ∘L V
  have hP : P.IsPositive := isPositive_one_sub_comp_adjoint _ (norm_stinespringV_le φ hφ)
  -- `D⋆ P D = φ(a⋆a) - φ(a)⋆φ(a) = 0`
  have hD : adjoint D ∘L P ∘L D = 0 := by
    have h := map_mul_sub_eq φ a (star a)
    rw [map_star, ← ha, sub_self, map_star (stinespringRep φ), star_eq_adjoint] at h
    rw [adjoint_comp, comp_assoc]
    exact h.symm
  -- hence `P D = 0`
  have hPD : ∀ x, P (D x) = 0 := by
    intro x
    have h1 := norm_apply_sq_le_of_sub_sq hP (isPositive_defect_sub_sq φ hφ) (D x)
    have h2 : ⟪P (D x), D x⟫_ℂ = 0 := by
      rw [← adjoint_inner_left,
        show adjoint D (P (D x)) = (adjoint D ∘L P ∘L D) x from rfl, hD]
      simp
    rw [h2, map_zero] at h1
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (by positivity)))
  rw [← sub_eq_zero, map_mul_sub_eq]
  ext x
  simp only [comp_apply, zero_apply]
  change adjoint V (stinespringRep φ b (P (D x))) = 0
  rw [hPD, map_zero, map_zero]

/-- **Bimodule property** (Proposition 1.5.7 (2)), right version: if `φ(aa⋆) = φ(a)φ(a)⋆` then
`φ(a b) = φ(a) φ(b)` for every `b`. -/
theorem map_mul_right_of_eq (hφ : ‖φ 1‖ ≤ 1) {a : A}
    (ha : φ (a * star a) = φ a * star (φ a)) (b : A) : φ (a * b) = φ a * φ b := by
  have ha' : φ (star (star a) * star a) = star (φ (star a)) * φ (star a) := by
    rw [star_star, map_star, star_star, ha]
  have h := congrArg star (map_mul_left_of_eq φ hφ ha' (star b))
  rwa [← map_star, star_mul, star_star, star_star, star_mul, ← map_star, ← map_star, star_star,
    star_star] at h

/-! ### The multiplicative domain -/

/-- `a` lies in the multiplicative domain of `φ`. -/
def IsMultiplicative (a : A) : Prop :=
  φ (star a * a) = star (φ a) * φ a ∧ φ (a * star a) = φ a * star (φ a)

variable {φ}

lemma IsMultiplicative.star_mem {a : A} (ha : IsMultiplicative φ a) :
    IsMultiplicative φ (star a) := by
  refine ⟨?_, ?_⟩ <;> simp only [star_star, map_star]
  · exact ha.2
  · exact ha.1

variable (hφ : ‖φ 1‖ ≤ 1)
include hφ

lemma IsMultiplicative.map_mul_left {a : A} (ha : IsMultiplicative φ a) (b : A) :
    φ (b * a) = φ b * φ a := map_mul_left_of_eq φ hφ ha.1 b

lemma IsMultiplicative.map_mul_right {a : A} (ha : IsMultiplicative φ a) (b : A) :
    φ (a * b) = φ a * φ b := map_mul_right_of_eq φ hφ ha.2 b

lemma IsMultiplicative.mul {a b : A} (ha : IsMultiplicative φ a) (hb : IsMultiplicative φ b) :
    IsMultiplicative φ (a * b) := by
  have has := ha.star_mem
  have hbs := hb.star_mem
  refine ⟨?_, ?_⟩
  · calc φ (star (a * b) * (a * b)) = φ ((star b * star a * a) * b) := by
          simp only [star_mul, mul_assoc]
      _ = φ (star b) * φ (star a) * φ a * φ b := by
          rw [hb.map_mul_left hφ, ha.map_mul_left hφ, has.map_mul_left hφ]
      _ = star (φ (a * b)) * φ (a * b) := by
          rw [ha.map_mul_right hφ, star_mul, map_star, map_star]
          simp only [mul_assoc]
  · calc φ (a * b * star (a * b)) = φ (a * ((b * star b) * star a)) := by
          simp only [star_mul, mul_assoc]
      _ = φ a * (φ b * φ (star b) * φ (star a)) := by
          rw [ha.map_mul_right hφ, has.map_mul_left hφ, hbs.map_mul_left hφ]
      _ = φ (a * b) * star (φ (a * b)) := by
          rw [ha.map_mul_right hφ, star_mul, map_star, map_star]
          simp only [mul_assoc]

lemma IsMultiplicative.add {a b : A} (ha : IsMultiplicative φ a) (hb : IsMultiplicative φ b) :
    IsMultiplicative φ (a + b) := by
  have has := ha.star_mem
  have hbs := hb.star_mem
  refine ⟨?_, ?_⟩
  · simp only [star_add, add_mul, mul_add, map_add, ha.1, hb.1, ha.map_mul_left hφ,
      hb.map_mul_left hφ, map_star]
  · simp only [star_add, add_mul, mul_add, map_add, ha.2, hb.2, has.map_mul_left hφ,
      hbs.map_mul_left hφ, map_star]

omit hφ in
lemma IsMultiplicative.smul (c : ℂ) {a : A} (ha : IsMultiplicative φ a) :
    IsMultiplicative φ (c • a) := by
  refine ⟨?_, ?_⟩
  · simp only [star_smul, smul_mul_smul_comm, map_smul, ha.1]
  · simp only [star_smul, smul_mul_smul_comm, map_smul, ha.2]

variable (φ) in
/-- The **multiplicative domain** of a c.c.p. map (Definition 1.5.8): a non-unital
⋆-subalgebra of `A` on which `φ` is multiplicative. -/
def multiplicativeDomain : NonUnitalStarSubalgebra ℂ A where
  carrier := {a | IsMultiplicative φ a}
  zero_mem' := by simp [IsMultiplicative]
  add_mem' ha hb := ha.add hφ hb
  mul_mem' ha hb := ha.mul hφ hb
  smul_mem' c _ ha := ha.smul c
  star_mem' {a} ha := IsMultiplicative.star_mem (a := a) ha

lemma mem_multiplicativeDomain {a : A} :
    a ∈ multiplicativeDomain φ hφ ↔ IsMultiplicative φ a := Iff.rfl

/-- `φ` is multiplicative on its multiplicative domain. -/
theorem map_mul_of_mem_multiplicativeDomain {a b : A} (ha : a ∈ multiplicativeDomain φ hφ) :
    φ (a * b) = φ a * φ b ∧ φ (b * a) = φ b * φ a :=
  ⟨ha.map_mul_right hφ b, ha.map_mul_left hφ b⟩

/-- The multiplicative domain is norm closed, so it is a C⋆-subalgebra
(Proposition 1.5.7 (3)). -/
theorem isClosed_multiplicativeDomain :
    IsClosed (multiplicativeDomain φ hφ : Set A) := by
  have hc : Continuous φ := (toContinuousLinearMap φ).continuous
  refine IsClosed.inter (isClosed_eq ?_ ?_) (isClosed_eq ?_ ?_) <;> fun_prop

end BrownOzawa
