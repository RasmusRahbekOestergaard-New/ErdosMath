import Mathlib

/-!
# The 3×3 lemma (nine lemma) for modules

Consider a commutative 3×3 diagram of `R`-modules

```
A₁ --f₁--> A₂ --g₁--> A₃
|a₁        |a₂        |a₃
B₁ --f₂--> B₂ --g₂--> B₃
|b₁        |b₂        |b₃
C₁ --f₃--> C₂ --g₃--> C₃
```

whose three columns are short exact. If two of the rows are short exact, so is the third
(for the middle row one also needs `g₂ ∘ f₂ = 0`).
-/

set_option linter.unusedVariables false

namespace HomologicalAlgebraExtra

/-- **The 3×3 lemma, bottom row.** Columns short exact and the top two rows short exact imply
the bottom row is short exact. -/
theorem nine_lemma_bottom {R A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃ : Type*} [Ring R]
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂] [AddCommGroup A₃] [Module R A₃]
    [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂] [AddCommGroup B₃] [Module R B₃]
    [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂] [AddCommGroup C₃] [Module R C₃]
    (f₁ : A₁ →ₗ[R] A₂) (g₁ : A₂ →ₗ[R] A₃) (f₂ : B₁ →ₗ[R] B₂) (g₂ : B₂ →ₗ[R] B₃)
    (f₃ : C₁ →ₗ[R] C₂) (g₃ : C₂ →ₗ[R] C₃)
    (a₁ : A₁ →ₗ[R] B₁) (a₂ : A₂ →ₗ[R] B₂) (a₃ : A₃ →ₗ[R] B₃)
    (b₁ : B₁ →ₗ[R] C₁) (b₂ : B₂ →ₗ[R] C₂) (b₃ : B₃ →ₗ[R] C₃)
    (sq₁ : f₂ ∘ₗ a₁ = a₂ ∘ₗ f₁) (sq₂ : g₂ ∘ₗ a₂ = a₃ ∘ₗ g₁)
    (sq₃ : f₃ ∘ₗ b₁ = b₂ ∘ₗ f₂) (sq₄ : g₃ ∘ₗ b₂ = b₃ ∘ₗ g₂)
    (ha₁ : Function.Injective a₁) (ha₂ : Function.Injective a₂) (ha₃ : Function.Injective a₃)
    (hab₁ : Function.Exact a₁ b₁) (hab₂ : Function.Exact a₂ b₂) (hab₃ : Function.Exact a₃ b₃)
    (hb₁ : Function.Surjective b₁) (hb₂ : Function.Surjective b₂) (hb₃ : Function.Surjective b₃)
    (hf₁ : Function.Injective f₁) (hfg₁ : Function.Exact f₁ g₁) (hg₁ : Function.Surjective g₁)
    (hf₂ : Function.Injective f₂) (hfg₂ : Function.Exact f₂ g₂) (hg₂ : Function.Surjective g₂) :
    Function.Injective f₃ ∧ Function.Exact f₃ g₃ ∧ Function.Surjective g₃ := by
  have s₁ : ∀ x, f₂ (a₁ x) = a₂ (f₁ x) := LinearMap.congr_fun sq₁
  have s₂ : ∀ x, g₂ (a₂ x) = a₃ (g₁ x) := LinearMap.congr_fun sq₂
  have s₃ : ∀ x, f₃ (b₁ x) = b₂ (f₂ x) := LinearMap.congr_fun sq₃
  have s₄ : ∀ x, g₃ (b₂ x) = b₃ (g₂ x) := LinearMap.congr_fun sq₄
  refine ⟨?_, ?_, ?_⟩
  · -- f₃ is injective
    rw [injective_iff_map_eq_zero]
    intro c₁ hc
    obtain ⟨x₁, rfl⟩ := hb₁ c₁
    obtain ⟨z₂, hz₂⟩ := (hab₂ (f₂ x₁)).mp (by rw [← s₃, hc])
    obtain ⟨z₁, hz₁⟩ := (hfg₁ z₂).mp (ha₃ (by rw [← s₂, hz₂, hfg₂.apply_apply_eq_zero, map_zero]))
    have : x₁ = a₁ z₁ := hf₂ (by rw [s₁, hz₁, hz₂])
    rw [this, hab₁.apply_apply_eq_zero]
  · intro c₂
    constructor
    · intro hc
      obtain ⟨y₂, rfl⟩ := hb₂ c₂
      obtain ⟨z₃, hz₃⟩ := (hab₃ (g₂ y₂)).mp (by rw [← s₄, hc])
      obtain ⟨z₂, rfl⟩ := hg₁ z₃
      obtain ⟨x₁, hx₁⟩ := (hfg₂ (y₂ - a₂ z₂)).mp (by rw [map_sub, s₂, hz₃, sub_self])
      refine ⟨b₁ x₁, ?_⟩
      rw [s₃, hx₁, map_sub, hab₂.apply_apply_eq_zero, sub_zero]
    · rintro ⟨c₁, rfl⟩
      obtain ⟨x₁, rfl⟩ := hb₁ c₁
      rw [s₃, s₄, hfg₂.apply_apply_eq_zero, map_zero]
  · intro c₃
    obtain ⟨y₃, rfl⟩ := hb₃ c₃
    obtain ⟨y₂, rfl⟩ := hg₂ y₃
    exact ⟨b₂ y₂, s₄ y₂⟩

/-- **The 3×3 lemma, top row.** Columns short exact and the bottom two rows short exact imply
the top row is short exact. -/
theorem nine_lemma_top {R A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃ : Type*} [Ring R]
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂] [AddCommGroup A₃] [Module R A₃]
    [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂] [AddCommGroup B₃] [Module R B₃]
    [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂] [AddCommGroup C₃] [Module R C₃]
    (f₁ : A₁ →ₗ[R] A₂) (g₁ : A₂ →ₗ[R] A₃) (f₂ : B₁ →ₗ[R] B₂) (g₂ : B₂ →ₗ[R] B₃)
    (f₃ : C₁ →ₗ[R] C₂) (g₃ : C₂ →ₗ[R] C₃)
    (a₁ : A₁ →ₗ[R] B₁) (a₂ : A₂ →ₗ[R] B₂) (a₃ : A₃ →ₗ[R] B₃)
    (b₁ : B₁ →ₗ[R] C₁) (b₂ : B₂ →ₗ[R] C₂) (b₃ : B₃ →ₗ[R] C₃)
    (sq₁ : f₂ ∘ₗ a₁ = a₂ ∘ₗ f₁) (sq₂ : g₂ ∘ₗ a₂ = a₃ ∘ₗ g₁)
    (sq₃ : f₃ ∘ₗ b₁ = b₂ ∘ₗ f₂) (sq₄ : g₃ ∘ₗ b₂ = b₃ ∘ₗ g₂)
    (ha₁ : Function.Injective a₁) (ha₂ : Function.Injective a₂) (ha₃ : Function.Injective a₃)
    (hab₁ : Function.Exact a₁ b₁) (hab₂ : Function.Exact a₂ b₂) (hab₃ : Function.Exact a₃ b₃)
    (hb₁ : Function.Surjective b₁) (hb₂ : Function.Surjective b₂) (hb₃ : Function.Surjective b₃)
    (hf₂ : Function.Injective f₂) (hfg₂ : Function.Exact f₂ g₂) (hg₂ : Function.Surjective g₂)
    (hf₃ : Function.Injective f₃) (hfg₃ : Function.Exact f₃ g₃) (hg₃ : Function.Surjective g₃) :
    Function.Injective f₁ ∧ Function.Exact f₁ g₁ ∧ Function.Surjective g₁ := by
  have s₁ : ∀ x, f₂ (a₁ x) = a₂ (f₁ x) := LinearMap.congr_fun sq₁
  have s₂ : ∀ x, g₂ (a₂ x) = a₃ (g₁ x) := LinearMap.congr_fun sq₂
  have s₃ : ∀ x, f₃ (b₁ x) = b₂ (f₂ x) := LinearMap.congr_fun sq₃
  have s₄ : ∀ x, g₃ (b₂ x) = b₃ (g₂ x) := LinearMap.congr_fun sq₄
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    apply ha₁; apply hf₂
    rw [s₁, s₁, h]
  · intro z₂
    constructor
    · intro hz
      obtain ⟨x₁, hx₁⟩ := (hfg₂ (a₂ z₂)).mp (by rw [s₂, hz, map_zero])
      obtain ⟨z₁, hz₁⟩ := (hab₁ x₁).mp (hf₃ (by rw [s₃, hx₁, hab₂.apply_apply_eq_zero, map_zero]))
      exact ⟨z₁, ha₂ (by rw [← s₁, hz₁, hx₁])⟩
    · rintro ⟨z₁, rfl⟩
      apply ha₃
      rw [← s₂, ← s₁, hfg₂.apply_apply_eq_zero, map_zero]
  · intro z₃
    obtain ⟨y₂, hy₂⟩ := hg₂ (a₃ z₃)
    obtain ⟨c₁, hc₁⟩ := (hfg₃ (b₂ y₂)).mp (by rw [s₄, hy₂, hab₃.apply_apply_eq_zero])
    obtain ⟨x₁, rfl⟩ := hb₁ c₁
    obtain ⟨z₂, hz₂⟩ := (hab₂ (y₂ - f₂ x₁)).mp (by rw [map_sub, ← s₃, hc₁, sub_self])
    refine ⟨z₂, ha₃ ?_⟩
    rw [← s₂, hz₂, map_sub, hy₂, hfg₂.apply_apply_eq_zero, sub_zero]

/-- **The 3×3 lemma, middle row.** Columns short exact, the outer rows short exact and
`g₂ ∘ f₂ = 0` imply the middle row is short exact. -/
theorem nine_lemma_middle {R A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃ : Type*} [Ring R]
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂] [AddCommGroup A₃] [Module R A₃]
    [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂] [AddCommGroup B₃] [Module R B₃]
    [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂] [AddCommGroup C₃] [Module R C₃]
    (f₁ : A₁ →ₗ[R] A₂) (g₁ : A₂ →ₗ[R] A₃) (f₂ : B₁ →ₗ[R] B₂) (g₂ : B₂ →ₗ[R] B₃)
    (f₃ : C₁ →ₗ[R] C₂) (g₃ : C₂ →ₗ[R] C₃)
    (a₁ : A₁ →ₗ[R] B₁) (a₂ : A₂ →ₗ[R] B₂) (a₃ : A₃ →ₗ[R] B₃)
    (b₁ : B₁ →ₗ[R] C₁) (b₂ : B₂ →ₗ[R] C₂) (b₃ : B₃ →ₗ[R] C₃)
    (sq₁ : f₂ ∘ₗ a₁ = a₂ ∘ₗ f₁) (sq₂ : g₂ ∘ₗ a₂ = a₃ ∘ₗ g₁)
    (sq₃ : f₃ ∘ₗ b₁ = b₂ ∘ₗ f₂) (sq₄ : g₃ ∘ₗ b₂ = b₃ ∘ₗ g₂)
    (ha₁ : Function.Injective a₁) (ha₂ : Function.Injective a₂) (ha₃ : Function.Injective a₃)
    (hab₁ : Function.Exact a₁ b₁) (hab₂ : Function.Exact a₂ b₂) (hab₃ : Function.Exact a₃ b₃)
    (hb₁ : Function.Surjective b₁) (hb₂ : Function.Surjective b₂) (hb₃ : Function.Surjective b₃)
    (hf₁ : Function.Injective f₁) (hfg₁ : Function.Exact f₁ g₁) (hg₁ : Function.Surjective g₁)
    (hf₃ : Function.Injective f₃) (hfg₃ : Function.Exact f₃ g₃) (hg₃ : Function.Surjective g₃)
    (hcomp : g₂ ∘ₗ f₂ = 0) :
    Function.Injective f₂ ∧ Function.Exact f₂ g₂ ∧ Function.Surjective g₂ := by
  have s₁ : ∀ x, f₂ (a₁ x) = a₂ (f₁ x) := LinearMap.congr_fun sq₁
  have s₂ : ∀ x, g₂ (a₂ x) = a₃ (g₁ x) := LinearMap.congr_fun sq₂
  have s₃ : ∀ x, f₃ (b₁ x) = b₂ (f₂ x) := LinearMap.congr_fun sq₃
  have s₄ : ∀ x, g₃ (b₂ x) = b₃ (g₂ x) := LinearMap.congr_fun sq₄
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := (hab₁ x).mp (hf₃ (by rw [s₃, hx, map_zero, map_zero]))
    have : f₁ z = 0 := ha₂ (by rw [← s₁, hx, map_zero])
    rw [hf₁ (this.trans (map_zero f₁).symm), map_zero]
  · intro y₂
    constructor
    · intro hy
      obtain ⟨c₁, hc₁⟩ := (hfg₃ (b₂ y₂)).mp (by rw [s₄, hy, map_zero])
      obtain ⟨x₁, rfl⟩ := hb₁ c₁
      obtain ⟨z₂, hz₂⟩ := (hab₂ (y₂ - f₂ x₁)).mp (by rw [map_sub, ← s₃, hc₁, sub_self])
      obtain ⟨z₁, hz₁⟩ := (hfg₁ z₂).mp (ha₃ (by
        rw [← s₂, hz₂, map_sub, hy, zero_sub, ← LinearMap.comp_apply g₂ f₂, hcomp,
          LinearMap.zero_apply, neg_zero, map_zero]))
      refine ⟨x₁ + a₁ z₁, ?_⟩
      rw [map_add, s₁, hz₁, hz₂, add_sub_cancel]
    · rintro ⟨x, rfl⟩
      rw [← LinearMap.comp_apply g₂ f₂, hcomp, LinearMap.zero_apply]
  · intro y₃
    obtain ⟨c₂, hc₂⟩ := hg₃ (b₃ y₃)
    obtain ⟨y₂, rfl⟩ := hb₂ c₂
    obtain ⟨z₃, hz₃⟩ := (hab₃ (y₃ - g₂ y₂)).mp (by rw [map_sub, ← s₄, hc₂, sub_self])
    obtain ⟨z₂, rfl⟩ := hg₁ z₃
    refine ⟨y₂ + a₂ z₂, ?_⟩
    rw [map_add, s₂, hz₃, add_sub_cancel]

end HomologicalAlgebraExtra
