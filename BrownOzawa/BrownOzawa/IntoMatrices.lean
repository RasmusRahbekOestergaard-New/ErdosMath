import BrownOzawa.Choi

/-!
# Completely positive maps into matrix algebras (Brown–Ozawa, Proposition 1.5.14)

For a linear map `φ : A → Mₙ(ℂ)` define the functional `φ̂ : Mₙ(A) → ℂ`,
`φ̂([aᵢⱼ]) = ∑ᵢⱼ φ(aᵢⱼ)ᵢⱼ`. Then `φ` is completely positive iff `φ̂` is positive
(`BrownOzawa.exists_cp_iff_hat_nonneg`).

The book's proof of the "if" direction uses the GNS representation of `φ̂`. The proof here is
algebraic. A matrix `X ∈ Mₖ(Mₙ(ℂ))` is positive iff `∑ v̄ₚᵢ (Xₚq)ᵢⱼ v_qj ≥ 0` for all vectors `v`
(`BrownOzawa.cstarMatrix_nonneg_iff`, through `Mₖ(Mₙ(ℂ)) ≅ M_{k×n}(ℂ)`). For `M = s⋆s ∈ Mₖ(A)`
that sum for `φₖ(M)` equals `φ̂(Y)` with `Y = ∑ₗ [tₗᵢ⋆ tₗⱼ]ᵢⱼ ≥ 0`, `tₗᵢ = ∑ₚ vₚᵢ sₗₚ`.
-/

open scoped CStarAlgebra ComplexOrder MatrixOrder

noncomputable section

namespace BrownOzawa

variable {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]

/-! ### `Mₖ(Mₙ(ℂ)) ≅ M_{k×n}(ℂ)` as ordered ⋆-rings -/

/-- Flattening a block matrix, as a ⋆-ring isomorphism. -/
def flattenEquiv : CStarMatrix k k (CStarMatrix n n ℂ) ≃⋆+* Matrix (k × n) (k × n) ℂ where
  toFun X := fun x y => X x.1 y.1 x.2 y.2
  invFun Y := fun p q => fun i j => Y (p, i) (q, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' X Y := by
    ext x y
    change (X * Y) x.1 y.1 x.2 y.2 = ∑ z : k × n, X x.1 z.1 x.2 z.2 * Y z.1 y.1 z.2 y.2
    rw [Fintype.sum_prod_type, CStarMatrix.mul_apply, CStarMatrix.sum_apply']
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [CStarMatrix.mul_apply]
  map_star' X := by
    ext x y
    simp only [CStarMatrix.star_apply]
    rfl

/-- Positivity in `Mₖ(Mₙ(ℂ))` tested on vectors. -/
theorem cstarMatrix_nonneg_iff (X : CStarMatrix k k (CStarMatrix n n ℂ)) :
    0 ≤ X ↔ ∀ v : k → n → ℂ,
      0 ≤ ∑ p, ∑ q, ∑ i, ∑ j, star (v p i) * X p q i j * v q j := by
  have h0 : 0 ≤ X ↔ 0 ≤ flattenEquiv X := by
    rw [← map_zero (flattenEquiv (k := k) (n := n))]
    exact (map_le_map_iff flattenEquiv).symm
  rw [h0, Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec_of_complex]
  have key : ∀ x : k × n → ℂ, dotProduct (star x) (Matrix.mulVec (flattenEquiv X) x) =
      ∑ p, ∑ q, ∑ i, ∑ j, star (x (p, i)) * X p q i j * x (q, j) := by
    intro x
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum, Pi.star_apply,
      mul_assoc]
    rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm]
    rfl
  simp only [key]
  exact ⟨fun h v => h (Function.uncurry v), fun h x => h (Function.curry x)⟩

/-! ### The functional `φ̂` -/

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- `φ̂([aᵢⱼ]) = ∑ᵢⱼ φ(aᵢⱼ)ᵢⱼ`. -/
def hat (φ : A →ₗ[ℂ] CStarMatrix n n ℂ) : CStarMatrix n n A →ₗ[ℂ] ℂ where
  toFun a := ∑ i, ∑ j, φ (a i j) i j
  map_add' a b := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change φ (a i j + b i j) i j = _
    rw [map_add]
    rfl
  map_smul' c a := by
    simp only [Finset.smul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change φ (c • a i j) i j = _
    rw [map_smul]
    rfl

lemma hat_apply (φ : A →ₗ[ℂ] CStarMatrix n n ℂ) (a : CStarMatrix n n A) :
    hat φ a = ∑ i, ∑ j, φ (a i j) i j := rfl

/-- The computation behind the "if" direction. -/
lemma sum_map_star_mul_self_eq (φ : A →ₗ[ℂ] CStarMatrix n n ℂ) {k : Type*} [Fintype k]
    (s : CStarMatrix k k A) (v : k → n → ℂ) :
    ∑ p, ∑ q, ∑ i, ∑ j, star (v p i) * (star s * s).map φ p q i j * v q j =
      hat φ (∑ l, rankOne fun i => ∑ p, v p i • s l p) := by
  simp only [hat_apply, CStarMatrix.sum_apply', rankOne_apply, CStarMatrix.map_apply,
    CStarMatrix.mul_apply, CStarMatrix.star_apply, star_sum, star_smul, Finset.sum_mul,
    Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul, Finset.sum_mul, CStarMatrix.sum_apply']
  simp only [← Fintype.sum_prod_type']
  let e : k × k × n × n × k ≃ k × n × n × k × k :=
    { toFun := fun x => (x.2.2.2.2, x.2.2.1, x.2.2.2.1, x.2.1, x.1)
      invFun := fun y => (y.2.2.2.2, y.2.2.2.1, y.2.1, y.2.2.1, y.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun x => ?_
  change _ = (star (v x.1 x.2.2.1) * v x.2.1 x.2.2.2.1) *
    φ (star (s x.2.2.2.2 x.1) * s x.2.2.2.2 x.2.1) x.2.2.1 x.2.2.2.1
  ring

/-- **Proposition 1.5.14**: `φ : A → Mₙ(ℂ)` is completely positive iff `φ̂` is positive on
`Mₙ(A)`. -/
theorem exists_cp_iff_hat_nonneg (φ : A →ₗ[ℂ] CStarMatrix n n ℂ) :
    (∃ ψ : A →CP CStarMatrix n n ℂ, ψ.toLinearMap = φ) ↔
      ∀ a : CStarMatrix n n A, 0 ≤ a → 0 ≤ hat φ a := by
  constructor
  · rintro ⟨ψ, rfl⟩ a ha
    have h := (cstarMatrix_nonneg_iff _).mp (ψ.map_cstarMatrix_nonneg a ha)
      (fun p i => if p = i then 1 else 0)
    convert h using 1
    simp [hat_apply, CStarMatrix.map_apply]
    rfl
  · intro h
    refine ⟨{ toLinearMap := φ, map_cstarMatrix_nonneg' := fun k M hM => ?_ }, rfl⟩
    rw [StarOrderedRing.nonneg_iff] at hM
    induction hM using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      refine (cstarMatrix_nonneg_iff _).mpr fun v => ?_
      change 0 ≤ ∑ p, ∑ q, ∑ i, ∑ j, star (v p i) * (star s * s).map φ p q i j * v q j
      rw [sum_map_star_mul_self_eq]
      exact h _ (Finset.sum_nonneg fun l _ => rankOne_nonneg _)
    | zero =>
      have : (0 : CStarMatrix (Fin k) (Fin k) A).map φ = 0 :=
        CStarMatrix.ext fun i j => map_zero φ
      change 0 ≤ (0 : CStarMatrix (Fin k) (Fin k) A).map φ
      rw [this]
    | add x y _ _ hx hy =>
      have : (x + y).map φ = x.map φ + y.map φ :=
        CStarMatrix.ext fun i j => map_add φ (x i j) (y i j)
      change 0 ≤ (x + y).map φ
      rw [this]
      exact add_nonneg hx hy

end BrownOzawa
