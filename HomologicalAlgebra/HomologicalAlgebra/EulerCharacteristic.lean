import Mathlib

/-!
# Euler characteristic of a complex equals that of its homology

Let `0 → V₀ → V₁ → ⋯ → Vₙ → 0` be a cochain complex of finite-dimensional vector spaces
(`dᵢ : Vᵢ → Vᵢ₊₁`, `dᵢ₊₁ ∘ dᵢ = 0`, `dₙ = 0`). Then
`∑ (-1)ⁱ dim Vᵢ = ∑ (-1)ⁱ dim Hⁱ`, where `H⁰ = ker d₀` and `Hⁱ⁺¹ = ker dᵢ₊₁ / im dᵢ`.

Mathlib defines both Euler characteristics (`HomologicalComplex.eulerChar`,
`HomologicalComplex.homologyEulerChar`) but does not prove that they agree.
-/

namespace HomologicalAlgebraExtra

open LinearMap Module

variable {k : Type*} [Field k]

/-- Dimension of `ker dᵢ₊₁ / im dᵢ`, written as a quotient of `ker dᵢ₊₁`. -/
private lemma finrank_homology_eq {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] [FiniteDimensional k V]
    (d : U →ₗ[k] V) (d' : V →ₗ[k] W) (h : d' ∘ₗ d = 0) :
    (finrank k (ker d' ⧸ (range d).comap (ker d').subtype) : ℤ) =
      finrank k (ker d') - finrank k (range d) := by
  have hle : range d ≤ ker d' := by
    rintro _ ⟨x, rfl⟩
    simpa using LinearMap.congr_fun h x
  have h1 := Submodule.finrank_quotient_add_finrank ((range d).comap (ker d').subtype)
  have h2 := LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)
  omega

/-- **Euler characteristic of a finite complex = Euler characteristic of its homology.**
For a cochain complex `0 → V₀ → V₁ → ⋯ → Vₙ → 0` of finite-dimensional vector spaces,
`∑ᵢ (-1)ⁱ dim Vᵢ = dim ker d₀ + ∑ᵢ (-1)ⁱ⁺¹ dim (ker dᵢ₊₁ / im dᵢ)`. -/
theorem sum_neg_one_pow_finrank_eq_homology (V : ℕ → Type*) [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)] (d : ∀ i, V i →ₗ[k] V (i + 1))
    (hd : ∀ i, d (i + 1) ∘ₗ d i = 0) (n : ℕ) (hn : d n = 0) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * finrank k (V i) =
      finrank k (ker (d 0)) +
        ∑ i ∈ Finset.range n, (-1 : ℤ) ^ (i + 1) *
          finrank k (ker (d (i + 1)) ⧸ (range (d i)).comap (ker (d (i + 1))).subtype) := by
  have rn : ∀ i, (finrank k (V i) : ℤ) = finrank k (range (d i)) + finrank k (ker (d i)) := by
    intro i; exact_mod_cast (finrank_range_add_finrank_ker (d i)).symm
  -- the identity with the boundary term `(-1)ⁿ dim im dₙ`
  have key : ∀ m, ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * finrank k (V i) =
      finrank k (ker (d 0)) +
        ∑ i ∈ Finset.range m, (-1 : ℤ) ^ (i + 1) *
          finrank k (ker (d (i + 1)) ⧸ (range (d i)).comap (ker (d (i + 1))).subtype) +
        (-1 : ℤ) ^ m * finrank k (range (d m)) := by
    intro m
    induction m with
    | zero => simp [rn 0]; ring
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
        finrank_homology_eq (d m) (d (m + 1)) (hd m), rn (m + 1), pow_succ]
      ring
  rw [key n, hn, LinearMap.range_zero, finrank_bot, Nat.cast_zero, mul_zero, add_zero]

end HomologicalAlgebraExtra
