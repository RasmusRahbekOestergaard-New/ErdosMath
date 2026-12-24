import Mathlib

/-!
# Additive Hilbert 90 in all degrees

For a finite Galois extension `L/K`, `Hⁿ(Gal(L/K), L) = 0` for all `n ≥ 1` (a TODO in Mathlib's
`Hilbert90.lean`). By the normal basis theorem `L` is, as a `Gal(L/K)`-module, coinduced from the
trivial subgroup, so Shapiro's lemma reduces to the cohomology of the trivial group.
-/

namespace GroupCohomologyExtra
open groupCohomology CategoryTheory

variable (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Coordinates of `σ x` in the normal basis are those of `x`, shifted by `σ⁻¹`. -/
theorem repr_apply_aut (σ : Gal(L/K)) (x : L) (h : Gal(L/K)) :
    (IsGalois.normalBasis K L).repr (σ x) h = (IsGalois.normalBasis K L).repr x (σ⁻¹ * h) := by
  set b := IsGalois.normalBasis K L
  have := b.ext (f₁ := (Finsupp.lapply h) ∘ₗ b.repr.toLinearMap ∘ₗ σ.toLinearMap)
    (f₂ := (Finsupp.lapply (σ⁻¹ * h)) ∘ₗ b.repr.toLinearMap) (fun e => by
      classical
      simp only [LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_coe, Finsupp.lapply_apply]
      have hb : σ (b e) = b (σ * e) := by
        simp only [b]
        rw [IsGalois.normalBasis_apply (e := e), IsGalois.normalBasis_apply (e := σ * e),
          AlgEquiv.mul_apply]
      show (b.repr (σ (b e))) h = _
      rw [hb, b.repr_self, b.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      congr 1
      apply propext
      constructor
      · rintro rfl; group
      · intro h'; rw [h']; group)
  exact LinearMap.congr_fun this x

noncomputable abbrev coindModel : Rep ℤ Gal(L/K) :=
  Rep.coind (⊥ : Subgroup Gal(L/K)).subtype (Rep.trivial ℤ (⊥ : Subgroup Gal(L/K)) K)

noncomputable def toCoind : L ≃ₗ[ℤ] (coindModel K L).V :=
  ((IsGalois.normalBasis K L).equivFun.restrictScalars ℤ).trans <|
  (LinearEquiv.funCongrLeft ℤ K (Equiv.inv Gal(L/K))).trans <|
  (LinearEquiv.ofTop _ (by
    ext f; simp only [Submodule.mem_top, iff_true]
    intro s h
    have : s = 1 := Subsingleton.elim _ _
    subst this; simp)).symm

theorem toCoind_apply (x : L) (g : Gal(L/K)) :
    (toCoind K L x).1 g = (IsGalois.normalBasis K L).repr x g⁻¹ := rfl

theorem toCoind_smul (σ : Gal(L/K)) (x : L) :
    toCoind K L (σ x) = (coindModel K L).ρ σ (toCoind K L x) := by
  apply Subtype.ext
  funext g
  rw [toCoind_apply, repr_apply_aut]
  show _ = (toCoind K L x).1 (g * σ)
  rw [toCoind_apply, mul_inv_rev]

/-- **Additive Hilbert 90 in all degrees.** `Hⁿ⁺¹(Gal(L/K), L) = 0` for a finite Galois extension. -/
theorem isZero_groupCohomology_succ (n : ℕ) :
    Limits.IsZero (groupCohomology (Rep.ofAlgebraAut K L) (n + 1)) := by
  have hz : Limits.IsZero (groupCohomology (coindModel K L) (n + 1)) :=
    (isZero_groupCohomology_succ_of_subsingleton _ n).of_iso (coindIso _ (n + 1))
  refine hz.of_iso (mapIso (MulEquiv.refl _) (toCoind K L).symm ?_ (n + 1)).symm
  intro σ
  ext F
  apply (toCoind K L).injective
  change toCoind K L ((toCoind K L).symm ((coindModel K L).ρ σ F)) =
    toCoind K L (σ ((toCoind K L).symm F))
  rw [toCoind_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end GroupCohomologyExtra
