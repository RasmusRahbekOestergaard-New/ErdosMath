import BrownOzawa.IntoMatrices

/-!
# Positive maps on operator systems (Brown–Ozawa, Lemma 1.5.15 and Corollary 1.5.16)

An *operator subsystem* of a unital C⋆-algebra `A` is a self-adjoint subspace `E ⊆ A` containing
the unit.

* `BrownOzawa.IsOperatorSystem.norm_eq_map_one` (**Lemma 1.5.15**): a positive linear functional
  `ψ : E → ℂ` has `‖ψ‖ = ψ(1)`, and `norm_eq_extension_nonneg`: any norm-preserving extension
  of `ψ` to `A` is positive.
* `BrownOzawa.IsOperatorSystem.exists_positive_extension` (Krein's extension theorem): every
  positive functional on `E` extends to a positive functional on `A`.
* `BrownOzawa.IsOperatorSystem.exists_cp_extension` (**Corollary 1.5.16**): every completely
  positive map `φ : E → Mₙ(ℂ)` extends to a completely positive map `A → Mₙ(ℂ)`.

The proofs follow the book. For 1.5.15: a positive functional takes real values on self-adjoint
elements (`h = ‖h‖ 1 - (‖h‖ 1 - h)`), hence satisfies `ψ(x⋆) = conj ψ(x)`; after rotating `x`
by a unimodular scalar, `|ψ(x)| = ψ((x + x⋆)/2) ≤ ψ(1) ‖x‖`. For 1.5.16: `φ̂` is positive on the
operator system `Mₙ(E) ⊆ Mₙ(A)`, extends by Krein's theorem to a positive functional `F` on
`Mₙ(A)`, and `F = ψ̂` for the map `ψ(a)ᵢⱼ = F(a eᵢⱼ)`, which is completely positive by
Proposition 1.5.14.
-/

open scoped ComplexOrder CStarAlgebra MatrixOrder
open Complex

noncomputable section

namespace BrownOzawa

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- An operator subsystem of a unital C⋆-algebra: a self-adjoint subspace containing `1`. -/
structure IsOperatorSystem (E : Submodule ℂ A) : Prop where
  one_mem : (1 : A) ∈ E
  star_mem : ∀ {x : A}, x ∈ E → star x ∈ E

namespace IsOperatorSystem

variable {E : Submodule ℂ A} (hE : IsOperatorSystem E)

/-- The unit, as an element of `E`. -/
def one : E := ⟨1, hE.one_mem⟩

/-- The adjoint, as a map on `E`. -/
def star' (x : E) : E := ⟨star (x : A), hE.star_mem x.2⟩

omit [PartialOrder A] [StarOrderedRing A] in
@[simp] lemma coe_one : ((hE.one : E) : A) = 1 := rfl
omit [PartialOrder A] [StarOrderedRing A] in
@[simp] lemma coe_star' (x : E) : ((hE.star' x : E) : A) = star (x : A) := rfl

section lemmas

variable {ψ : E →ₗ[ℂ] ℂ} (hψ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ψ x)
include hE hψ

lemma map_one_nonneg : 0 ≤ ψ hE.one := hψ _ zero_le_one

/-- On a self-adjoint element, `ψ(h) ≤ ‖h‖ ψ(1)`. -/
lemma map_le_norm_mul (x : E) (hx : IsSelfAdjoint (x : A)) :
    ψ x ≤ (‖(x : A)‖ : ℂ) * ψ hE.one := by
  have hmem : 0 ≤ (((‖(x : A)‖ : ℂ) • hE.one - x : E) : A) := by
    have h1 : (((‖(x : A)‖ : ℂ) • hE.one - x : E) : A) = algebraMap ℝ A ‖(x : A)‖ - x := by
      simp [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
    rw [h1, sub_nonneg]
    exact hx.le_algebraMap_norm_self
  have := hψ _ hmem
  rwa [map_sub, map_smul, smul_eq_mul, sub_nonneg] at this

/-- A positive functional is real on self-adjoint elements. -/
lemma im_map_eq_zero (x : E) (hx : IsSelfAdjoint (x : A)) : (ψ x).im = 0 := by
  have h1 := (Complex.le_def.mp (map_le_norm_mul hE hψ x hx)).2
  have h2 := (Complex.le_def.mp (map_one_nonneg hE hψ)).2
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] at h1
  simp only [zero_im] at h2
  rw [h1, ← h2, mul_zero]

/-- `ψ(x⋆) = conj ψ(x)`. -/
lemma map_star' (x : E) : ψ (hE.star' x) = starRingEnd ℂ (ψ x) := by
  have h1 := im_map_eq_zero hE hψ (x + hE.star' x) (by
    simp [IsSelfAdjoint, add_comm])
  have h2 := im_map_eq_zero hE hψ (I • (x - hE.star' x)) (by
    simp only [IsSelfAdjoint, Submodule.coe_smul, Submodule.coe_sub, coe_star', star_smul,
      star_sub, star_star, Complex.star_def, conj_I, neg_smul, smul_sub]
    abel)
  rw [map_add, add_im] at h1
  rw [map_smul, map_sub, smul_eq_mul, mul_im, I_re, I_im, sub_re, sub_im] at h2
  apply Complex.ext
  · simp only [conj_re]; linarith
  · simp only [conj_im]; linarith

/-- The key estimate of Lemma 1.5.15: `|ψ(x)| ≤ ψ(1) ‖x‖`. -/
lemma norm_map_le (x : E) : ‖ψ x‖ ≤ (ψ hE.one).re * ‖(x : A)‖ := by
  set c := ψ x with hc
  have hre1 : 0 ≤ (ψ hE.one).re := (Complex.le_def.mp (map_one_nonneg hE hψ)).1
  rcases eq_or_ne c 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have hcn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
  set l : ℂ := starRingEnd ℂ c / ‖c‖ with hl
  have hl1 : ‖l‖ = 1 := by
    rw [hl, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
  set y : E := l • x with hy
  have hψy : ψ y = (‖c‖ : ℂ) := by
    rw [hy, map_smul, smul_eq_mul, ← hc, hl, div_mul_eq_mul_div, Complex.conj_mul',
      pow_two, mul_div_assoc, div_self hcn, mul_one]
  set z : E := (1 / 2 : ℂ) • (y + hE.star' y) with hz
  have hzsa : IsSelfAdjoint (z : A) := by
    have : IsSelfAdjoint ((y : A) + star (y : A)) := by
      simp [IsSelfAdjoint, add_comm]
    simp only [hz, Submodule.coe_smul, Submodule.coe_add, coe_star']
    exact (show IsSelfAdjoint (1 / 2 : ℂ) by
      rw [IsSelfAdjoint, Complex.star_def, map_div₀, map_one, map_ofNat]).smul this
  have hψz : ψ z = (‖c‖ : ℂ) := by
    rw [hz, map_smul, map_add, map_star' hE hψ, hψy, Complex.conj_ofReal, smul_eq_mul]
    ring
  have hzn : ‖(z : A)‖ ≤ ‖(x : A)‖ := by
    calc ‖(z : A)‖ = ‖(1 / 2 : ℂ)‖ * ‖(y : A) + star (y : A)‖ := by
          simp only [hz, Submodule.coe_smul, Submodule.coe_add, coe_star', norm_smul]
      _ ≤ ‖(1 / 2 : ℂ)‖ * (‖(y : A)‖ + ‖star (y : A)‖) := by gcongr; exact norm_add_le _ _
      _ = ‖(y : A)‖ := by rw [norm_star]; norm_num; ring
      _ = ‖(x : A)‖ := by rw [hy, Submodule.coe_smul, norm_smul, hl1, one_mul]
  have key := (Complex.le_def.mp (map_le_norm_mul hE hψ z hzsa)).1
  rw [hψz, ofReal_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at key
  calc ‖c‖ ≤ ‖(z : A)‖ * (ψ hE.one).re := key
    _ ≤ ‖(x : A)‖ * (ψ hE.one).re := by gcongr
    _ = _ := mul_comm _ _

end lemmas

omit [PartialOrder A] [StarOrderedRing A] in
lemma norm_one_le : ‖(1 : A)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · simp [Subsingleton.elim (1 : A) 0]
  · rw [CStarRing.norm_one]

/-- **Lemma 1.5.15**: a positive functional on an operator system has norm `ψ(1)`. -/
theorem norm_eq_map_one (ψ : E →L[ℂ] ℂ) (hψ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ψ x) :
    (‖ψ‖ : ℂ) = ψ hE.one := by
  have hψ' : ∀ x : E, 0 ≤ (x : A) → 0 ≤ (ψ : E →ₗ[ℂ] ℂ) x := hψ
  have h1 := map_one_nonneg hE hψ'
  have him : (ψ hE.one).im = 0 := ((Complex.le_def.mp h1).2).symm
  have hle : ‖ψ‖ ≤ (ψ hE.one).re :=
    ψ.opNorm_le_bound (Complex.le_def.mp h1).1 fun x => norm_map_le hE hψ' x
  have hge : (ψ hE.one).re ≤ ‖ψ‖ := by
    calc (ψ hE.one).re ≤ ‖ψ hE.one‖ := Complex.re_le_norm _
      _ ≤ ‖ψ‖ * ‖(hE.one : E)‖ := ψ.le_opNorm _
      _ ≤ ‖ψ‖ * 1 := by
          gcongr
          exact norm_one_le
      _ = ‖ψ‖ := mul_one _
  apply Complex.ext
  · simp [le_antisymm hle hge]
  · simp [him]

include hE in
/-- **Lemma 1.5.15**, second part: a norm-preserving extension of a positive functional on an
operator system is positive. -/
theorem norm_eq_extension_nonneg (ψ : E →L[ℂ] ℂ) (hψ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ψ x)
    (g : A →L[ℂ] ℂ) (hg : ∀ x : E, g x = ψ x) (hn : ‖g‖ = ‖ψ‖) {a : A} (ha : 0 ≤ a) :
    0 ≤ g a := by
  have hmono : Monotone g := by
    rw [ContinuousLinearMap.monotone_iff_opNorm_eq_map_one, hn, norm_eq_map_one hE ψ hψ,
      ← hg]
    rfl
  simpa using hmono ha

include hE in
/-- **Krein's extension theorem**: a positive functional on an operator system extends to a
positive functional on the whole C⋆-algebra. -/
theorem exists_positive_extension (ψ : E →ₗ[ℂ] ℂ) (hψ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ψ x) :
    ∃ g : A →L[ℂ] ℂ, (∀ x : E, g x = ψ x) ∧ ∀ a : A, 0 ≤ a → 0 ≤ g a := by
  let ψc : E →L[ℂ] ℂ := ψ.mkContinuous _ fun x => norm_map_le hE hψ x
  obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq E ψc
  exact ⟨g, hg, fun a ha => norm_eq_extension_nonneg hE ψc hψ g hg hn ha⟩

/-! ### Corollary 1.5.16 -/

section CP

variable {m : ℕ}

/-- A linear map `φ : E → Mₘ(ℂ)` on an operator system is *completely positive* if each
amplification `φₖ : Mₖ(E) → Mₖ(Mₘ(ℂ))` sends positive matrices (positive in `Mₖ(A)`) to positive
matrices. -/
def IsCompletelyPositiveOn (φ : E →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ (k : ℕ) (X : CStarMatrix (Fin k) (Fin k) A) (hX : ∀ i j, X i j ∈ E), 0 ≤ X →
    0 ≤ (CStarMatrix.ofMatrix fun i j => φ ⟨X i j, hX i j⟩ :
      CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin m) (Fin m) ℂ))

variable (E m) in
/-- `Mₘ(E)`, as a subspace of `Mₘ(A)`. -/
def matrices : Submodule ℂ (CStarMatrix (Fin m) (Fin m) A) where
  carrier := {X | ∀ i j, X i j ∈ E}
  add_mem' hX hY i j := E.add_mem (hX i j) (hY i j)
  zero_mem' _ _ := E.zero_mem
  smul_mem' c _ hX i j := E.smul_mem c (hX i j)

include hE in
lemma isOperatorSystem_matrices : IsOperatorSystem (matrices E m) where
  one_mem i j := by
    rw [CStarMatrix.one_apply]
    split_ifs
    · exact hE.one_mem
    · exact E.zero_mem
  star_mem {X} hX i j := by
    rw [CStarMatrix.star_apply]
    exact hE.star_mem (hX j i)

/-- `φ̂(X) = ∑ᵢⱼ φ(xᵢⱼ)ᵢⱼ` on `Mₘ(E)`. -/
def hatOn (φ : E →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ) : matrices E m →ₗ[ℂ] ℂ where
  toFun X := ∑ i, ∑ j, φ ⟨(X : CStarMatrix (Fin m) (Fin m) A) i j, X.2 i j⟩ i j
  map_add' X Y := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← CStarMatrix.add_apply, ← map_add]
    rfl
  map_smul' c X := by
    simp only [Finset.smul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← CStarMatrix.smul_apply, ← map_smul]
    rfl

omit [PartialOrder A] [StarOrderedRing A] in
lemma hatOn_apply (φ : E →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ) (X : matrices E m) :
    hatOn φ X = ∑ i, ∑ j, φ ⟨(X : CStarMatrix (Fin m) (Fin m) A) i j, X.2 i j⟩ i j := rfl

/-- `φ̂` is positive on `Mₘ(E)` when `φ` is completely positive. -/
lemma hatOn_nonneg {φ : E →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ} (hφ : IsCompletelyPositiveOn φ)
    (X : matrices E m) (hX : 0 ≤ (X : CStarMatrix (Fin m) (Fin m) A)) : 0 ≤ hatOn φ X := by
  have h := (cstarMatrix_nonneg_iff _).mp (hφ m X X.2 hX) (fun p i => if p = i then 1 else 0)
  convert h using 1
  simp [hatOn_apply]
  rfl

/-- The matrix `a eᵢⱼ ∈ Mₘ(A)`. -/
def unitL (i j : Fin m) : A →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) A where
  toFun a := CStarMatrix.ofMatrix fun p q => if p = i ∧ q = j then a else 0
  map_add' a b := CStarMatrix.ext fun p q => by
    change (if _ then a + b else 0) = (if _ then a else 0) + (if _ then b else 0)
    split_ifs <;> simp
  map_smul' c a := CStarMatrix.ext fun p q => by
    change (if _ then c • a else 0) = c • (if _ then a else 0)
    split_ifs <;> simp

omit [PartialOrder A] [StarOrderedRing A] in
lemma unitL_apply (i j p q : Fin m) (a : A) :
    unitL i j a p q = if p = i ∧ q = j then a else 0 := rfl

omit [PartialOrder A] [StarOrderedRing A] in
lemma eq_sum_unitL (X : CStarMatrix (Fin m) (Fin m) A) : X = ∑ i, ∑ j, unitL i j (X i j) := by
  refine CStarMatrix.ext fun p q => ?_
  simp only [CStarMatrix.sum_apply', unitL_apply]
  rw [Finset.sum_eq_single p (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single q (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- The map `a ↦ [F(a eᵢⱼ)]ᵢⱼ` attached to a functional `F` on `Mₘ(A)`. -/
def ofFunctional (F : CStarMatrix (Fin m) (Fin m) A →ₗ[ℂ] ℂ) :
    A →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ where
  toFun a := CStarMatrix.ofMatrix fun i j => F (unitL i j a)
  map_add' a b := CStarMatrix.ext fun i j => by
    change F (unitL i j (a + b)) = F (unitL i j a) + F (unitL i j b)
    rw [map_add, map_add]
  map_smul' c a := CStarMatrix.ext fun i j => by
    change F (unitL i j (c • a)) = c • F (unitL i j a)
    rw [map_smul, map_smul]

omit [PartialOrder A] [StarOrderedRing A] in
lemma hat_ofFunctional (F : CStarMatrix (Fin m) (Fin m) A →ₗ[ℂ] ℂ)
    (X : CStarMatrix (Fin m) (Fin m) A) : hat (ofFunctional F) X = F X := by
  conv_rhs => rw [eq_sum_unitL X]
  simp only [map_sum]
  rfl

include hE in
/-- **Corollary 1.5.16**: a completely positive map `φ : E → Mₘ(ℂ)` on an operator system
`E ⊆ A` extends to a completely positive map `A → Mₘ(ℂ)`. -/
theorem exists_cp_extension (φ : E →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ)
    (hφ : IsCompletelyPositiveOn φ) :
    ∃ Φ : A →CP CStarMatrix (Fin m) (Fin m) ℂ, ∀ x : E, Φ x = φ x := by
  obtain ⟨F, hF, hFpos⟩ := (isOperatorSystem_matrices (m := m) hE).exists_positive_extension
    (hatOn φ) (hatOn_nonneg hφ)
  obtain ⟨Φ, hΦ⟩ := (exists_cp_iff_hat_nonneg (A := A) (n := Fin m)
    (ofFunctional (F : CStarMatrix (Fin m) (Fin m) A →ₗ[ℂ] ℂ))).mpr
    fun X hX => by rw [hat_ofFunctional]; exact hFpos X hX
  refine ⟨Φ, fun x => CStarMatrix.ext fun i j => ?_⟩
  have hmem : unitL i j (x : A) ∈ matrices E m := fun p q => by
    rw [unitL_apply]; split_ifs
    · exact x.2
    · exact E.zero_mem
  have h1 : Φ x i j = hatOn φ ⟨unitL i j (x : A), hmem⟩ := by
    rw [← hF]
    change Φ.toLinearMap x i j = _
    rw [hΦ]
    rfl
  rw [h1, hatOn_apply]
  have h2 : ∀ p q, φ ⟨unitL i j (x : A) p q, hmem p q⟩ p q =
      if p = i ∧ q = j then φ x i j else 0 := by
    intro p q
    by_cases h : p = i ∧ q = j
    · obtain ⟨rfl, rfl⟩ := h
      simp [unitL_apply]
    · have : (⟨unitL i j (x : A) p q, hmem p q⟩ : E) = 0 := Subtype.ext (by simp [unitL_apply, h])
      rw [this, map_zero]
      simp [h, CStarMatrix.zero_apply]
  simp only [h2]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

end CP

end IsOperatorSystem

end BrownOzawa
