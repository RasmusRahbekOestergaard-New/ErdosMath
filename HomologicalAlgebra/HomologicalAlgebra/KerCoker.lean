import Mathlib

/-!
# The kernel–cokernel exact sequence of a composite

For linear maps `f : M → N` and `g : N → P` there is a six-term exact sequence
`0 → ker f → ker (g ∘ f) → ker g → coker f → coker (g ∘ f) → coker g → 0`.
It is a classical consequence of the snake lemma; here it is proved directly.
-/

namespace HomologicalAlgebraExtra

open LinearMap Submodule

variable {R M N P : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- **The kernel–cokernel sequence of a composite.** For `f : M →ₗ N` and `g : N →ₗ P` the
sequence
`0 → ker f → ker (g ∘ f) → ker g → N ⧸ range f → P ⧸ range (g ∘ f) → P ⧸ range g → 0`
is exact. The maps are the inclusion, `f`, the quotient map `y ↦ [y]`, the map induced by `g`,
and the natural projection. -/
theorem ker_coker_comp_exact (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    let a : ker f →ₗ[R] ker (g ∘ₗ f) := Submodule.inclusion (ker_le_ker_comp f g)
    let b : ker (g ∘ₗ f) →ₗ[R] ker g :=
      f.restrict (p := ker (g ∘ₗ f)) (q := ker g) (fun _ hx => by simpa using hx)
    let δ : ker g →ₗ[R] N ⧸ range f := (range f).mkQ ∘ₗ (ker g).subtype
    let c : N ⧸ range f →ₗ[R] P ⧸ range (g ∘ₗ f) :=
      (range f).mapQ (range (g ∘ₗ f)) g (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
    let d : P ⧸ range (g ∘ₗ f) →ₗ[R] P ⧸ range g := Submodule.factor (range_comp_le_range f g)
    Function.Injective a ∧ Function.Exact a b ∧ Function.Exact b δ ∧ Function.Exact δ c ∧
      Function.Exact c d ∧ Function.Surjective d := by
  intro a b δ c d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Submodule.inclusion_injective _
  · rintro ⟨x, hx⟩
    constructor
    · intro h
      have h' : f x = 0 := congrArg Subtype.val h
      exact ⟨⟨x, h'⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, hyx⟩
      have : y = x := congrArg Subtype.val hyx
      subst this
      exact Subtype.ext hy
  · rintro ⟨y, hy⟩
    constructor
    · intro h
      have h' : (range f).mkQ y = 0 := h
      obtain ⟨x, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp h'
      exact ⟨⟨x, by simpa using hy⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, hxy⟩
      have : f x = y := congrArg Subtype.val hxy
      subst this
      show (range f).mkQ (f x) = 0
      simp
  · intro z
    induction z using Submodule.Quotient.induction_on with
    | H y =>
    constructor
    · intro h
      have h' : Submodule.Quotient.mk (p := range (g ∘ₗ f)) (g y) = 0 := h
      obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp h'
      refine ⟨⟨y - f x, ?_⟩, ?_⟩
      · simp only [mem_ker, map_sub]
        rw [sub_eq_zero]; simpa using hx.symm
      · show (range f).mkQ (y - f x) = _
        simp
    · rintro ⟨⟨y', hy'⟩, hyy⟩
      have hyy' : Submodule.Quotient.mk (p := range f) y' = Submodule.Quotient.mk y := hyy
      rw [← hyy']
      show Submodule.Quotient.mk (p := range (g ∘ₗ f)) (g y') = 0
      rw [show g y' = 0 from hy']
      simp
  · intro z
    induction z using Submodule.Quotient.induction_on with
    | H w =>
    constructor
    · intro h
      have h' : Submodule.Quotient.mk (p := range g) w = 0 := h
      obtain ⟨y, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp h'
      exact ⟨Submodule.Quotient.mk y, rfl⟩
    · rintro ⟨y, hy⟩
      rw [← hy]
      induction y using Submodule.Quotient.induction_on with
      | H y =>
      show Submodule.Quotient.mk (p := range g) (g y) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩
  · intro z
    induction z using Submodule.Quotient.induction_on with
    | H w => exact ⟨Submodule.Quotient.mk w, rfl⟩

end HomologicalAlgebraExtra
