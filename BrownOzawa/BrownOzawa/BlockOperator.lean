import Mathlib

/-!
# Positivity in `Mₙ(𝔹(H))` through `𝔹(Hⁿ)`

A matrix `T ∈ Mₙ(𝔹(H))` acts on `Hⁿ = H ⊕ ⋯ ⊕ H` by `(T ξ)ₚ = ∑_q T_pq ξ_q`. This gives an
injective ⋆-homomorphism `Mₙ(𝔹(H)) → 𝔹(Hⁿ)` (`BrownOzawa.blockHom`). Injective ⋆-homomorphisms
between C⋆-algebras are order embeddings, so

`BrownOzawa.cstarMatrix_clm_nonneg_iff`: `T ≥ 0 ↔ ∑_{p,q} ⟪ξ_p, T_pq ξ_q⟫ ≥ 0` for all `ξ ∈ Hⁿ`.

This is how positivity of operator matrices is checked in the proof of Arveson's extension
theorem, where the matrices are only known through their quadratic forms.
-/

open scoped ComplexOrder InnerProductSpace
open ContinuousLinearMap

noncomputable section

namespace BrownOzawa

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (H) in
/-- `Hⁿ`, the `ℓ²` direct sum of `n` copies of `H`. -/
abbrev Hn (n : ℕ) := PiLp 2 (fun _ : Fin n => H)

/-- The operator on `Hⁿ` of a matrix of operators: `(T ξ)ₚ = ∑_q T_pq ξ_q`. -/
def blockOp {n : ℕ} (T : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)) : Hn H n →L[ℂ] Hn H n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun p => ∑ q, T p q ∘L PiLp.proj 2 (fun _ : Fin n => H) q)

omit [CompleteSpace H] in
lemma blockOp_apply {n : ℕ} (T : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)) (x : Hn H n)
    (p : Fin n) : (blockOp T x) p = ∑ q, T p q (x q) := by
  simp [blockOp]

omit [CompleteSpace H] in
lemma inner_blockOp {n : ℕ} (T : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)) (x y : Hn H n) :
    ⟪x, blockOp T y⟫_ℂ = ∑ p, ∑ q, ⟪x p, T p q (y q)⟫_ℂ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [blockOp_apply, inner_sum]

/-- `T ↦ blockOp T` as a ⋆-homomorphism `Mₙ(𝔹(H)) → 𝔹(Hⁿ)`. -/
def blockHom (n : ℕ) : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H) →⋆ₙₐ[ℂ] (Hn H n →L[ℂ] Hn H n) where
  toFun := blockOp
  map_smul' c T := by
    ext x p
    simp [blockOp_apply, Finset.smul_sum]
  map_zero' := by
    ext x p
    simp [blockOp_apply]
  map_add' S T := by
    ext x p
    simp [blockOp_apply, Finset.sum_add_distrib]
  map_mul' S T := by
    ext x p
    change blockOp (S * T) x p = blockOp S (blockOp T x) p
    simp_rw [blockOp_apply, CStarMatrix.mul_apply, sum_apply,
      map_sum]
    exact Finset.sum_comm
  map_star' T := by
    refine (eq_adjoint_iff _ _).mpr fun x y => ?_
    change ⟪blockOp (star T) x, y⟫_ℂ = ⟪x, blockOp T y⟫_ℂ
    rw [inner_blockOp, PiLp.inner_apply]
    simp_rw [blockOp_apply, sum_inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [CStarMatrix.star_apply, star_eq_adjoint, adjoint_inner_left]

lemma blockHom_apply {n : ℕ} (T : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)) :
    blockHom (H := H) n T = blockOp T := rfl

lemma blockHom_injective (n : ℕ) : Function.Injective (blockHom (H := H) n) := by
  intro S T h
  refine CStarMatrix.ext fun p q => ContinuousLinearMap.ext fun v => ?_
  have := congrArg (fun U : Hn H n →L[ℂ] Hn H n => U (PiLp.single 2 q v) p) h
  simp only [blockHom_apply, blockOp_apply] at this
  simpa [PiLp.single_apply, Pi.single_apply, apply_ite] using this

/-- **Positivity of operator matrices**: `T ∈ Mₙ(𝔹(H))` is positive iff
`∑_{p,q} ⟪ξ_p, T_pq ξ_q⟫ ≥ 0` for every `ξ ∈ Hⁿ`. -/
theorem cstarMatrix_clm_nonneg_iff {n : ℕ} (T : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)) :
    0 ≤ T ↔ ∀ ξ : Fin n → H, 0 ≤ ∑ p, ∑ q, ⟪ξ p, T p q (ξ q)⟫_ℂ := by
  have e : ∀ x : Hn H n, ⟪blockHom (H := H) n T x, x⟫_ℂ =
      starRingEnd ℂ (∑ p, ∑ q, ⟪x p, T p q (x q)⟫_ℂ) := fun x => by
    rw [← inner_blockOp, inner_conj_symm]; rfl
  have key : ∀ z : ℂ, ((((starRingEnd ℂ z).re : ℝ) : ℂ) = starRingEnd ℂ z ∧
      0 ≤ (starRingEnd ℂ z).re) ↔ 0 ≤ z := fun z => by
    rw [Complex.le_def, Complex.conj_re]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa using h2, ?_⟩
      have := congrArg Complex.im h1
      simp only [Complex.ofReal_im, Complex.conj_im] at this
      simp only [Complex.zero_im]
      linarith
    · rintro ⟨h1, h2⟩
      simp only [Complex.zero_re, Complex.zero_im] at h1 h2
      refine ⟨Complex.ext (by simp) (by simp [← h2]), h1⟩
  rw [← NonUnitalStarAlgHom.map_le_map_iff (blockHom (H := H) n) (blockHom_injective n),
    map_zero, nonneg_iff_isPositive, isPositive_iff_complex]
  simp only [e]
  have key' : ∀ z : ℂ, ((RCLike.re (starRingEnd ℂ z) : ℂ) = starRingEnd ℂ z ∧
      0 ≤ RCLike.re (starRingEnd ℂ z)) ↔ 0 ≤ z := key
  simp only [key']
  constructor
  · intro h ξ
    simpa using h (WithLp.toLp 2 ξ)
  · intro h x
    exact h x

end BrownOzawa
