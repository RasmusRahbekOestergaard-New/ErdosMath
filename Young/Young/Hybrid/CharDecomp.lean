/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SmoothWeight

/-!
# Characters to coprime moduli

For `(q, p) = 1` every character mod `qp` is `χψ` for a unique pair `(χ mod q, ψ mod p)`
(`prodChar_bijective`). Young's Section 5.2 splits `ψ mod qk` this way into a part mod the
`k`-coprime part of `q` and a part mod the `k`-smooth part times `k`.
-/

open Finset

namespace Young.Hybrid

theorem card_dirichletCharacter (n : ℕ) [NeZero n] :
    Fintype.card (DirichletCharacter ℂ n) = n.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ n

/-- For coprime levels, `(χ, ψ) ↦ χψ` is a bijection onto the characters mod `qp`. -/
theorem prodChar_bijective {q p : ℕ} [NeZero q] [NeZero p] (hqp : Nat.Coprime q p) :
    Function.Bijective (fun y : DirichletCharacter ℂ q × DirichletCharacter ℂ p ↦
      prodChar y.1 y.2) := by
  have : NeZero (q * p) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne p)⟩
  have hinj : Function.Injective (fun y : DirichletCharacter ℂ q × DirichletCharacter ℂ p ↦
      prodChar y.1 y.2) := fun y y' h ↦ by
    obtain ⟨h1, h2⟩ := prodChar_injective hqp h
    exact Prod.ext h1 h2
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  rw [Fintype.card_prod, card_dirichletCharacter, card_dirichletCharacter,
    card_dirichletCharacter, Nat.totient_mul hqp]

/-- Every character mod `qp` (coprime levels) is a product `χψ`. -/
theorem exists_prodChar {q p : ℕ} [NeZero q] [NeZero p] (hqp : Nat.Coprime q p)
    (φ : DirichletCharacter ℂ (q * p)) :
    ∃ χ : DirichletCharacter ℂ q, ∃ ψ : DirichletCharacter ℂ p, prodChar χ ψ = φ := by
  obtain ⟨y, hy⟩ := (prodChar_bijective hqp).2 φ
  exact ⟨y.1, y.2, hy⟩

/-- Sums over characters mod `qp` split as double sums. -/
theorem sum_prodChar {q p : ℕ} [NeZero q] [NeZero p] (hqp : Nat.Coprime q p) {β : Type*}
    [AddCommMonoid β] (F : DirichletCharacter ℂ (q * p) → β) :
    ∑ φ, F φ = ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ p, F (prodChar χ ψ) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective _ (prodChar_bijective hqp) _ _ fun _ ↦ rfl).symm

end Young.Hybrid
