import Mathlib

/-!
# Crossed homomorphisms on a free group

A crossed homomorphism (1-cocycle) on a free group may take arbitrary values on the generators:
for any action of `FreeGroup α` on an abelian group `A` and any `v : α → A` there is exactly one
1-cocycle `f` with `f (of a) = v a`. So `Z¹(F(α), A) ≅ A^α`.
-/

namespace GroupCohomologyExtra
open groupCohomology SemidirectProduct

variable {α A : Type*} [AddCommGroup A] [DistribMulAction (FreeGroup α) A]

theorem isCocycle₁_map_one {G : Type*} [Group G] [DistribMulAction G A] {f : G → A}
    (hf : IsCocycle₁ f) : f 1 = 0 := by
  have := hf 1 1
  simpa using this

theorem isCocycle₁_map_inv {G : Type*} [Group G] [DistribMulAction G A] {f : G → A}
    (hf : IsCocycle₁ f) (g : G) : f g⁻¹ = -(g⁻¹ • f g) := by
  have := hf g⁻¹ g
  rw [inv_mul_cancel, isCocycle₁_map_one hf] at this
  exact eq_neg_of_add_eq_zero_right this.symm

/-- A 1-cocycle on a free group can be prescribed freely on the generators. -/
theorem existsUnique_cocycle_freeGroup (v : α → A) :
    ∃! f : FreeGroup α → A, IsCocycle₁ f ∧ ∀ a, f (FreeGroup.of a) = v a := by
  let ψ : FreeGroup α →* MulAut (Multiplicative A) :=
    (MulAutMultiplicative A).symm.toMonoidHom.comp (DistribMulAction.toAddAut (FreeGroup α) A)
  have hψ : ∀ g a, ψ g (Multiplicative.ofAdd a) = Multiplicative.ofAdd (g • a) := fun _ _ => rfl
  let F : FreeGroup α →* Multiplicative A ⋊[ψ] FreeGroup α :=
    FreeGroup.lift (fun a => ⟨Multiplicative.ofAdd (v a), FreeGroup.of a⟩)
  have hFr : ∀ x, (F x).right = x := by
    have : (rightHom : Multiplicative A ⋊[ψ] FreeGroup α →* _).comp F = MonoidHom.id _ :=
      FreeGroup.ext_hom _ _ (fun a => by simp [F, rightHom])
    exact fun x => DFunLike.congr_fun this x
  let f₀ : FreeGroup α → A := fun x => Multiplicative.toAdd (F x).left
  have hf₀ : IsCocycle₁ f₀ := by
    intro g h
    simp only [f₀, map_mul, mul_left, hFr]
    rw [toAdd_mul, add_comm]
    congr 1
  have hv₀ : ∀ a, f₀ (FreeGroup.of a) = v a := fun a => by simp [f₀, F]
  refine ⟨f₀, ⟨hf₀, hv₀⟩, ?_⟩
  rintro f' ⟨hf', hv⟩
  funext x
  induction x using FreeGroup.induction_on with
  | C1 => rw [isCocycle₁_map_one hf', isCocycle₁_map_one hf₀]
  | of a => rw [hv, hv₀]
  | inv_of a ih => rw [isCocycle₁_map_inv hf', isCocycle₁_map_inv hf₀, ih]
  | mul x y hx hy => rw [hf', hf₀, hx, hy]

end GroupCohomologyExtra
