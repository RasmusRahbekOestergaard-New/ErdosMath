import Mathlib

open Matrix

namespace KTheoryExtra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]

open scoped commutatorElement

/-- `[t_ik(a), t_kj(1)] = t_ij(a)` in `SL ι F`, for distinct `i, j, k`. -/
private theorem transvection_eq_commutator {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (a : F) :
    SpecialLinearGroup.transvection hij a =
      ⁅SpecialLinearGroup.transvection hik a, SpecialLinearGroup.transvection hkj (1 : F)⁆ := by
  rw [commutatorElement_def, SpecialLinearGroup.transvection_inv, SpecialLinearGroup.transvection_inv]
  apply Subtype.ext
  simp [SpecialLinearGroup.transvection_coe, add_mul, mul_add, hik.symm, hkj.symm,
    hij.symm, single_mul_single_of_ne, ← single_neg]
  abel


/-- The diagonal matrix with diagonal `d`, as an element of `GL ι F`. -/
private noncomputable def dg (d : ι → Fˣ) : GL ι F :=
  ⟨diagonal (fun k ↦ (d k : F)), diagonal (fun k ↦ (((d k)⁻¹ : Fˣ) : F)), by simp, by simp⟩

private theorem dg_val (d : ι → Fˣ) : ((dg d : GL ι F) : Matrix ι ι F) = diagonal (fun k ↦ (d k : F)) := rfl

private theorem dg_inv_val (d : ι → Fˣ) :
    (((dg d)⁻¹ : GL ι F) : Matrix ι ι F) = diagonal (fun k ↦ (((d k)⁻¹ : Fˣ) : F)) := rfl

private theorem swap_mul_apply' (i j a b : ι) (M : Matrix ι ι F) :
    (Matrix.swap F i j * M) a b = M (Equiv.swap i j a) b := by
  by_cases ha : a = i
  · subst ha; simp
  by_cases ha' : a = j
  · subst ha'; simp
  rw [swap_mul_of_ne ha ha', Equiv.swap_apply_of_ne_of_ne ha ha']

private theorem mul_swap_apply' (i j a b : ι) (M : Matrix ι ι F) :
    (M * Matrix.swap F i j) a b = M a (Equiv.swap i j b) := by
  by_cases hb : b = i
  · subst hb; simp
  by_cases hb' : b = j
  · subst hb'; simp
  rw [mul_swap_of_ne hb hb', Equiv.swap_apply_of_ne_of_ne hb hb']

private theorem swap_mul_diagonal_mul_swap (i j : ι) (d : ι → F) :
    Matrix.swap F i j * diagonal d * Matrix.swap F i j = diagonal (d ∘ Equiv.swap i j) := by
  ext a b
  rw [mul_swap_apply', swap_mul_apply', diagonal_apply, diagonal_apply]
  simp only [(Equiv.swap i j).injective.eq_iff, Function.comp_apply]


open SpecialLinearGroup in
/-- Conjugating a transvection by a diagonal matrix rescales it. -/
private theorem dg_mul_transvection_mul_inv (d : ι → Fˣ) {i j : ι} (hij : i ≠ j) (b : F) :
    dg d * SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij b) * (dg d)⁻¹ =
      SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij ((d i : F) * b * ((d j)⁻¹ : Fˣ))) := by
  ext a c
  simp only [Units.val_mul, dg_val, dg_inv_val, diagonal_mul, mul_diagonal]
  change (d a : F) * (((1 : Matrix ι ι F) + single i j b) a c) * (((d c)⁻¹ : Fˣ) : F) =
    ((1 : Matrix ι ι F) + single i j ((d i : F) * b * ((d j)⁻¹ : Fˣ))) a c
  by_cases hac : a = c
  · subst hac
    have : ¬ (i = a ∧ j = a) := fun h ↦ hij (h.1.trans h.2.symm)
    simp [single_apply, one_apply, this]
  · by_cases h : i = a ∧ j = c
    · obtain ⟨rfl, rfl⟩ := h; simp [single_apply, one_apply, hac]
    · simp [single_apply, one_apply, hac, h]

/-- Inside `GL ι F`, the matrix exchanging `i` and `j` conjugates `diag(c⁻¹ at i)` to
`diag(c⁻¹ at j)`, so their commutator is `diag2n`: `c` at `i`, `c⁻¹` at `j`. -/
private theorem toGL_diag2n_eq_commutator {i j : ι} (hij : i ≠ j) (c : F) (hc : c ≠ 0) :
    SpecialLinearGroup.toGL (SpecialLinearGroup.diag2n hij c hc) =
      ⁅GeneralLinearGroup.swap F i j, dg (Function.update 1 i (Units.mk0 c hc)⁻¹)⁆ := by
  rw [commutatorElement_def]
  ext a b
  have hs : (GeneralLinearGroup.swap F i j)⁻¹ = GeneralLinearGroup.swap F i j := by
    rw [inv_eq_iff_mul_eq_one]; ext : 1; simp [swap_mul_self]
  rw [hs]
  simp only [Units.val_mul, show ((GeneralLinearGroup.swap F i j : GL ι F) : Matrix ι ι F) = Matrix.swap F i j from rfl, dg_val, dg_inv_val]
  rw [show Matrix.swap F i j * diagonal _ * Matrix.swap F i j * diagonal _ =
      (Matrix.swap F i j * diagonal _ * Matrix.swap F i j) * diagonal _ from rfl,
    swap_mul_diagonal_mul_swap, diagonal_mul_diagonal]
  change diagonal _ a b = _
  simp only [SpecialLinearGroup.diag2n_coe, diagonal_apply]
  by_cases hab : a = b
  · subst hab
    by_cases hi : a = i
    · subst hi; simp [Function.update_apply, hij, hij.symm]
    by_cases hj : a = j
    · subst hj; simp [Function.update_apply, hi]
    · simp [Function.update_apply, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  · simp [hab]


private theorem card_eq_two_of_forall {i j : ι} (hij : i ≠ j) (h : ∀ k, k = i ∨ k = j) :
    Fintype.card ι = 2 := by
  rw [← Finset.card_univ, show (Finset.univ : Finset ι) = {i, j} by
    ext k; simpa using h k, Finset.card_pair hij]

/-- Every transvection lies in the commutator subgroup of `GL ι F`, unless `ι` has exactly two
elements and `F = 𝔽₂`. -/
private theorem toGL_transvection_mem_commutator
    (H : Fintype.card ι ≠ 2 ∨ ∃ u : F, u ≠ 0 ∧ u ≠ 1) {i j : ι} (hij : i ≠ j) (a : F) :
    SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij a) ∈ commutator (GL ι F) := by
  by_cases hk : ∃ k, k ≠ i ∧ k ≠ j
  · obtain ⟨k, hki, hkj⟩ := hk
    rw [transvection_eq_commutator hij (Ne.symm hki) hkj a, map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  push Not at hk
  obtain ⟨u, hu0, hu1⟩ : ∃ u : F, u ≠ 0 ∧ u ≠ 1 := by
    refine H.resolve_left fun h2 ↦ h2 (card_eq_two_of_forall hij fun k ↦ ?_)
    by_cases hki : k = i
    · exact Or.inl hki
    · exact Or.inr (hk k hki)
  have hu : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  set D : ι → Fˣ := Function.update 1 i (Units.mk0 u hu0)
  set b : F := a / (u - 1)
  have key : ⁅dg D, SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij b)⁆ =
      SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij a) := by
    rw [commutatorElement_def, dg_mul_transvection_mul_inv, ← map_inv,
      SpecialLinearGroup.transvection_inv, ← map_mul, ← SpecialLinearGroup.transvection_add]
    congr 2
    simp only [D, Function.update_self, Function.update_of_ne hij.symm, Units.val_mk0,
      Pi.one_apply, inv_one, Units.val_one, mul_one, b]
    field_simp
    ring
  rw [← key]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- **`SK₁` of a field vanishes at every finite level**: the kernel of `det : GLₙ(F) → Fˣ` is
contained in the commutator subgroup, except for `GL₂(𝔽₂)`. -/
private theorem ker_det_le_commutator (H : Fintype.card ι ≠ 2 ∨ ∃ u : F, u ≠ 0 ∧ u ≠ 1) :
    (GeneralLinearGroup.det : GL ι F →* Fˣ).ker ≤ commutator (GL ι F) := by
  intro g hg
  have hdet : (g : Matrix ι ι F).det = 1 := by
    simpa using congrArg Units.val (MonoidHom.mem_ker.mp hg)
  rcases subsingleton_or_nontrivial ι with hι | hι
  · suffices g = 1 by rw [this]; exact one_mem _
    rcases isEmpty_or_nonempty ι with hι' | ⟨⟨i₀⟩⟩
    · ext a; exact isEmptyElim a
    · have : Unique ι := uniqueOfSubsingleton i₀
      ext a b
      rw [Subsingleton.elim a default, Subsingleton.elim b default]
      simpa [det_unique] using hdet
  set M : SpecialLinearGroup ι F := ⟨g, hdet⟩
  have hM : SpecialLinearGroup.toGL M = g := Units.ext rfl
  rw [← hM]
  refine SpecialLinearGroup.diagonal_transvection_induction'
    (fun A ↦ SpecialLinearGroup.toGL A ∈ commutator (GL ι F)) M ?_ ?_ ?_
  · intro i j hij c hc
    rw [toGL_diag2n_eq_commutator hij c hc]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · intro i j hij a
    exact toGL_transvection_mem_commutator H hij a
  · intro A B hA hB
    simpa only [map_mul] using mul_mem hA hB

/-- **The commutator subgroup of `GLₙ(F)` is `SLₙ(F)`** (the kernel of the determinant),
except for `GL₂(𝔽₂)`. -/
private theorem commutator_eq_ker_det (H : Fintype.card ι ≠ 2 ∨ ∃ u : F, u ≠ 0 ∧ u ≠ 1) :
    commutator (GL ι F) = (GeneralLinearGroup.det : GL ι F →* Fˣ).ker :=
  le_antisymm (Abelianization.commutator_subset_ker _) (ker_det_le_commutator H)

/-- **`K₁` of a field at finite level**: the determinant induces an isomorphism
`GLₙ(F)ᵃᵇ ≅ Fˣ` for `n ≥ 1`, except for `GL₂(𝔽₂)`. -/
private theorem exists_abelianization_mulEquiv_units [Nonempty ι]
    (H : Fintype.card ι ≠ 2 ∨ ∃ u : F, u ≠ 0 ∧ u ≠ 1) :
    ∃ e : Abelianization (GL ι F) ≃* Fˣ,
      ∀ g : GL ι F, e (Abelianization.of g) = GeneralLinearGroup.det g := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsurj : Function.Surjective (GeneralLinearGroup.det : GL ι F →* Fˣ) := by
    intro u
    refine ⟨dg (Function.update 1 i₀ u), Units.ext ?_⟩
    simp only [GeneralLinearGroup.val_det_apply, dg_val, det_diagonal]
    rw [Finset.prod_eq_single i₀ (fun k _ hk ↦ by simp [Function.update_of_ne hk])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  refine ⟨(QuotientGroup.quotientMulEquivOfEq (commutator_eq_ker_det H)).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hsurj), fun g ↦ rfl⟩

/-- The exception is genuine: in `GL₂(𝔽₂) ≅ S₃` the commutator subgroup is not the kernel of
the determinant (which is everything). The matrix swapping the two basis vectors acts on the
four vectors of `𝔽₂²` as an odd permutation. -/
private theorem commutator_GL_two_zmod_two_ne_ker_det :
    commutator (GL (Fin 2) (ZMod 2)) ≠ (GeneralLinearGroup.det : GL (Fin 2) (ZMod 2) →* _).ker := by
  intro h
  have hs : GeneralLinearGroup.swap (ZMod 2) (0 : Fin 2) 1 ∈
      (GeneralLinearGroup.det : GL (Fin 2) (ZMod 2) →* _).ker := by
    simp [MonoidHom.mem_ker, Subsingleton.elim _ (1 : (ZMod 2)ˣ)]
  rw [← h] at hs
  have hk := Abelianization.commutator_subset_ker
    (Equiv.Perm.sign.comp (MulAction.toPermHom (GL (Fin 2) (ZMod 2)) (Fin 2 → ZMod 2))) hs
  have hsign : Equiv.Perm.sign (MulAction.toPermHom (GL (Fin 2) (ZMod 2)) (Fin 2 → ZMod 2)
      (GeneralLinearGroup.swap (ZMod 2) (0 : Fin 2) 1)) = -1 := by decide
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hsign] at hk
  exact absurd hk (by decide)

end KTheoryExtra

open Matrix in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {F : Type*} [Field F]
    (H : Fintype.card ι ≠ 2 ∨ ∃ u : F, u ≠ 0 ∧ u ≠ 1) :
    ∃ e : Abelianization (GL ι F) ≃* Fˣ,
      ∀ g : GL ι F, e (Abelianization.of g) = GeneralLinearGroup.det g :=
  KTheoryExtra.exists_abelianization_mulEquiv_units H
