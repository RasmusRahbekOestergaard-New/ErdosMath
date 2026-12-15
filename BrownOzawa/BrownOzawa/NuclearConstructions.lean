import BrownOzawa.Nuclear
import BrownOzawa.IntoMatrices
import BrownOzawa.OperatorSystem

/-!
# Constructions of nuclear C⋆-algebras (Brown–Ozawa, Chapter 2)

* `BrownOzawa.IsNuclear.of_starAlgEquiv`: nuclearity is invariant under ⋆-isomorphism.
* `BrownOzawa.isNuclear_of_comm`: commutative unital C⋆-algebras are nuclear (Proposition 2.4.2),
  from `C(X)` nuclear and Gelfand duality `A ≅ C(Â)`.
* `BrownOzawa.IsNuclear.prod`: the direct sum `A ⊕ B` of nuclear C⋆-algebras is nuclear.

For the direct sum, approximations `A → Mₖ(ℂ) → A` and `B → Mₗ(ℂ) → B` are put side by side:
`(a, b) ↦ diag(φ₁(a), φ₂(b)) ∈ M_{k+l}(ℂ)` and `T ↦ (ψ₁(T₁₁), ψ₂(T₂₂))`, where `T₁₁, T₂₂` are the
diagonal corners. Complete positivity into `A ⊕ B` is checked through the injective
⋆-homomorphism `Mₙ(A ⊕ B) → Mₙ(A) ⊕ Mₙ(B)`, and the corners are contractions since
`diag(T₁₁, 0) = P T P` with `P = diag(1, 0)`.
-/

open scoped ComplexOrder CStarAlgebra

noncomputable section

namespace BrownOzawa

section Iso

variable {A B : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Nuclearity is invariant under ⋆-isomorphism. -/
theorem IsNuclear.of_starAlgEquiv (e : A ≃⋆ₐ[ℂ] B) (hA : IsNuclear A) : IsNuclear B := by
  have h := (hA.comp_left (CompletelyPositiveMap.ofClass e)
    (fun a => NonUnitalStarAlgHom.norm_apply_le e a)).comp_right
    (CompletelyPositiveMap.ofClass e.symm) (fun b => NonUnitalStarAlgHom.norm_apply_le e.symm b)
  have he : (⇑(CompletelyPositiveMap.ofClass e) ∘ id) ∘ ⇑(CompletelyPositiveMap.ofClass e.symm) =
      (id : B → B) := by
    funext b
    exact e.apply_symm_apply b
  rw [he] at h
  exact h

end Iso

/-- **Proposition 2.4.2** (unital case): commutative unital C⋆-algebras are nuclear. -/
theorem isNuclear_of_comm {A : Type*} [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    IsNuclear A :=
  IsNuclear.of_starAlgEquiv (gelfandStarTransform A).symm isNuclear_continuousMap

/-! ### Direct sums -/

namespace ProdSum

section Prod

variable {A B X : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra X] [PartialOrder X] [StarOrderedRing X]

/-- `Mₙ(A ⊕ B) → Mₙ(A) ⊕ Mₙ(B)`. -/
def split (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) (A × B) →⋆ₙₐ[ℂ]
      CStarMatrix (Fin n) (Fin n) A × CStarMatrix (Fin n) (Fin n) B :=
  (CStarMatrix.mapₙₐ (NonUnitalStarAlgHom.fst ℂ A B)).prod
    (CStarMatrix.mapₙₐ (NonUnitalStarAlgHom.snd ℂ A B))

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
lemma split_injective (n : ℕ) : Function.Injective (split (A := A) (B := B) n) := by
  intro M N h
  refine CStarMatrix.ext fun i j => Prod.ext ?_ ?_
  · exact congrArg (fun P => P.1 i j) h
  · exact congrArg (fun P => P.2 i j) h

/-- Two completely positive maps into `A` and `B` give one into `A ⊕ B`. -/
def prodCP (f : X →CP A) (g : X →CP B) : X →CP A × B where
  toLinearMap := f.toLinearMap.prod g.toLinearMap
  map_cstarMatrix_nonneg' n M hM := by
    rw [← NonUnitalStarAlgHom.map_le_map_iff (split (A := A) (B := B) n) (split_injective n), map_zero,
      Prod.le_def]
    exact ⟨f.map_cstarMatrix_nonneg' n M hM, g.map_cstarMatrix_nonneg' n M hM⟩

@[simp] lemma prodCP_apply (f : X →CP A) (g : X →CP B) (x : X) : prodCP f g x = (f x, g x) := rfl

end Prod

section Blocks

variable {k l : ℕ}

/-- The block-diagonal embedding `Mₖ(ℂ) ⊕ Mₗ(ℂ) → M_{k ⊔ l}(ℂ)`, as a function. -/
def blkF (p : CStarMatrix (Fin k) (Fin k) ℂ × CStarMatrix (Fin l) (Fin l) ℂ) :
    CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ :=
  CStarMatrix.ofMatrix
    (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm p.1) 0 0 (CStarMatrix.ofMatrix.symm p.2))

section entries

variable (p : CStarMatrix (Fin k) (Fin k) ℂ × CStarMatrix (Fin l) (Fin l) ℂ)

@[simp] lemma blkF_ll (i j : Fin k) : blkF p (.inl i) (.inl j) = p.1 i j := rfl
@[simp] lemma blkF_lr (i : Fin k) (j : Fin l) : blkF p (.inl i) (.inr j) = 0 := rfl
@[simp] lemma blkF_rl (i : Fin l) (j : Fin k) : blkF p (.inr i) (.inl j) = 0 := rfl
@[simp] lemma blkF_rr (i j : Fin l) : blkF p (.inr i) (.inr j) = p.2 i j := rfl

end entries

/-- The block-diagonal embedding `Mₖ(ℂ) ⊕ Mₗ(ℂ) → M_{k ⊔ l}(ℂ)`. -/
def blk (k l : ℕ) : CStarMatrix (Fin k) (Fin k) ℂ × CStarMatrix (Fin l) (Fin l) ℂ →⋆ₙₐ[ℂ]
    CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ where
  toFun := blkF
  map_smul' c p := CStarMatrix.ext fun i j => by
    rcases i with i | i <;> rcases j with j | j <;> simp [blkF_ll, blkF_lr, blkF_rl, blkF_rr]
  map_zero' := CStarMatrix.ext fun i j => by
    rcases i with i | i <;> rcases j with j | j <;> simp [blkF_ll, blkF_lr, blkF_rl, blkF_rr]
  map_add' p q := CStarMatrix.ext fun i j => by
    rcases i with i | i <;> rcases j with j | j <;> simp [blkF_ll, blkF_lr, blkF_rl, blkF_rr]
  map_mul' p q := CStarMatrix.ext fun i j => by
    rcases i with i | i <;> rcases j with j | j <;>
      simp [blkF_ll, blkF_lr, blkF_rl, blkF_rr, CStarMatrix.mul_apply, Fintype.sum_sum_type]
  map_star' p := CStarMatrix.ext fun i j => by
    rcases i with i | i <;> rcases j with j | j <;>
      simp [blkF_ll, blkF_lr, blkF_rl, blkF_rr, CStarMatrix.star_apply]

lemma blk_apply (p : CStarMatrix (Fin k) (Fin k) ℂ × CStarMatrix (Fin l) (Fin l) ℂ) :
    blk k l p = blkF p := rfl

lemma blk_injective : Function.Injective (blk k l) := by
  intro p q h
  refine Prod.ext (CStarMatrix.ext fun i j => ?_) (CStarMatrix.ext fun i j => ?_)
  · simpa [blk_apply] using congrArg (fun T => T (.inl i) (.inl j)) h
  · simpa [blk_apply] using congrArg (fun T => T (.inr i) (.inr j)) h

/-- The upper left corner `T ↦ T₁₁`. -/
def cor₁ (k l : ℕ) : CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ →CP
    CStarMatrix (Fin k) (Fin k) ℂ where
  toFun T := CStarMatrix.ofMatrix fun i j => T (.inl i) (.inl j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_cstarMatrix_nonneg' n M hM := by
    refine (cstarMatrix_nonneg_iff _).mpr fun v => ?_
    have h := (cstarMatrix_nonneg_iff M).mp hM fun p => Sum.elim (v p) 0
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, star_zero,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero] at h
    exact h

/-- The lower right corner `T ↦ T₂₂`. -/
def cor₂ (k l : ℕ) : CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ →CP
    CStarMatrix (Fin l) (Fin l) ℂ where
  toFun T := CStarMatrix.ofMatrix fun i j => T (.inr i) (.inr j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_cstarMatrix_nonneg' n M hM := by
    refine (cstarMatrix_nonneg_iff _).mpr fun v => ?_
    have h := (cstarMatrix_nonneg_iff M).mp hM fun p => Sum.elim 0 (v p)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, star_zero,
      zero_mul, mul_zero, Finset.sum_const_zero, zero_add] at h
    exact h

@[simp] lemma cor₁_apply (T : CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ) (i j : Fin k) :
    cor₁ k l T i j = T (.inl i) (.inl j) := rfl

@[simp] lemma cor₂_apply (T : CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ) (i j : Fin l) :
    cor₂ k l T i j = T (.inr i) (.inr j) := rfl

lemma cor₁_blk (p : CStarMatrix (Fin k) (Fin k) ℂ × CStarMatrix (Fin l) (Fin l) ℂ) :
    cor₁ k l (blk k l p) = p.1 := CStarMatrix.ext fun _ _ => rfl

lemma cor₂_blk (p : CStarMatrix (Fin k) (Fin k) ℂ × CStarMatrix (Fin l) (Fin l) ℂ) :
    cor₂ k l (blk k l p) = p.2 := CStarMatrix.ext fun _ _ => rfl

lemma norm_one_matrix_le (m : ℕ) : ‖(1 : CStarMatrix (Fin m) (Fin m) ℂ)‖ ≤ 1 :=
  IsOperatorSystem.norm_one_le (A := CStarMatrix (Fin m) (Fin m) ℂ)

/-- A compression `P T P` by an element of norm at most one is a contraction. -/
lemma norm_compress_le {P T : CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ} (hP : ‖P‖ ≤ 1) :
    ‖P * T * P‖ ≤ ‖T‖ :=
  calc ‖P * T * P‖ ≤ ‖P‖ * ‖T‖ * ‖P‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ 1 * ‖T‖ * 1 := by gcongr
    _ = ‖T‖ := by ring

lemma norm_cor₁_le (T : CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ) : ‖cor₁ k l T‖ ≤ ‖T‖ := by
  set P := blk k l (1, 0)
  have hP : ‖P‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le _ _).trans (by
    rw [Prod.norm_def, norm_zero]
    exact max_le (norm_one_matrix_le k) zero_le_one)
  have h1 : blk k l (cor₁ k l T, 0) = P * T * P := by
    refine CStarMatrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp [P, blk_apply, blkF_ll, blkF_lr, blkF_rl, blkF_rr, cor₁_apply, CStarMatrix.mul_apply,
        Fintype.sum_sum_type, CStarMatrix.one_apply]
  have h2 : ‖cor₁ k l T‖ = ‖blk k l (cor₁ k l T, 0)‖ := by
    rw [NonUnitalStarAlgHom.norm_map _ blk_injective, Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg _)]
  rw [h2, h1]
  exact norm_compress_le hP

lemma norm_cor₂_le (T : CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ) : ‖cor₂ k l T‖ ≤ ‖T‖ := by
  set P := blk k l (0, 1)
  have hP : ‖P‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le _ _).trans (by
    rw [Prod.norm_def, norm_zero]
    exact max_le zero_le_one (norm_one_matrix_le l))
  have h1 : blk k l (0, cor₂ k l T) = P * T * P := by
    refine CStarMatrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp [P, blk_apply, blkF_ll, blkF_lr, blkF_rl, blkF_rr, cor₂_apply, CStarMatrix.mul_apply,
        Fintype.sum_sum_type, CStarMatrix.one_apply]
  have h2 : ‖cor₂ k l T‖ = ‖blk k l (0, cor₂ k l T)‖ := by
    rw [NonUnitalStarAlgHom.norm_map _ blk_injective, Prod.norm_def, norm_zero,
      max_eq_right (norm_nonneg _)]
  rw [h2, h1]
  exact norm_compress_le hP

end Blocks

end ProdSum

open ProdSum in
/-- The direct sum `A ⊕ B` of nuclear C⋆-algebras is nuclear. -/
theorem IsNuclear.prod {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hA : IsNuclear A) (hB : IsNuclear B) : IsNuclear (A × B) := by
  classical
  intro F ε hε
  obtain ⟨k, φ₁, ψ₁, hφ₁, hψ₁, h₁⟩ := hA (F.image Prod.fst) ε hε
  obtain ⟨l, φ₂, ψ₂, hφ₂, hψ₂, h₂⟩ := hB (F.image Prod.snd) ε hε
  set R := CStarMatrix.reindexₐ ℂ ℂ (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k + l))
  let φ : A × B →CP CStarMatrix (Fin (k + l)) (Fin (k + l)) ℂ :=
    cpComp (CompletelyPositiveMap.ofClass R) <| cpComp (CompletelyPositiveMap.ofClass (blk k l)) <|
      prodCP (cpComp φ₁ (CompletelyPositiveMap.ofClass (NonUnitalStarAlgHom.fst ℂ A B)))
        (cpComp φ₂ (CompletelyPositiveMap.ofClass (NonUnitalStarAlgHom.snd ℂ A B)))
  let ψ : CStarMatrix (Fin (k + l)) (Fin (k + l)) ℂ →CP A × B :=
    cpComp (prodCP (cpComp ψ₁ (cor₁ k l)) (cpComp ψ₂ (cor₂ k l)))
      (CompletelyPositiveMap.ofClass R.symm)
  have hφ : ∀ x, φ x = R (blk k l (φ₁ x.1, φ₂ x.2)) := fun _ => rfl
  have hψ : ∀ T, ψ T = (ψ₁ (cor₁ k l (R.symm T)), ψ₂ (cor₂ k l (R.symm T))) := fun _ => rfl
  refine ⟨k + l, φ, ψ, fun x => ?_, fun T => ?_, fun x hx => ?_⟩
  · rw [hφ]
    refine (NonUnitalStarAlgHom.norm_apply_le R _).trans <|
      (NonUnitalStarAlgHom.norm_apply_le (blk k l) _).trans ?_
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le_max (hφ₁ _) (hφ₂ _)
  · rw [hψ, Prod.norm_def]
    have hR : ‖R.symm T‖ ≤ ‖T‖ := NonUnitalStarAlgHom.norm_apply_le R.symm T
    exact max_le ((hψ₁ _).trans ((norm_cor₁_le _).trans hR))
      ((hψ₂ _).trans ((norm_cor₂_le _).trans hR))
  · rw [hφ, hψ, R.symm_apply_apply, cor₁_blk, cor₂_blk, id, Prod.norm_def]
    exact max_lt (h₁ _ (Finset.mem_image_of_mem _ hx)) (h₂ _ (Finset.mem_image_of_mem _ hx))

end BrownOzawa
