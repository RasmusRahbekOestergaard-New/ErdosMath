/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.E2Help
import Young.Hybrid.SepCore
import Young.Hybrid.BilBlocks

/-!
# The shifted-line term of a family of pairs (Theorem 1.5, stage E2)

For a family of pairs `(j₁, j₂)` whose pair characters factor as `\bar Φ₁(j₁) Φ₂(j₂)`, with moduli
`q = a(j₁) b(j₂) q₀` and levels whose primes are those of `a(j₁)`, `b(j₂)` and `M₀`, the
shifted-line term `φ((t₂ - t₁)/T') e2Line` satisfies a bilinear bound through the large-sieve
bounds of the two sides (`e2_family_bound`).
-/

open Complex MeasureTheory Finset
open scoped ComplexConjugate FourierTransform ContDiff

namespace Young.Hybrid

/-- The scalar part of the separated integrand. -/
noncomputable def zFac (N' ε : ℝ) (q₀ M₀ : ℕ) (k : ℕ) (y : ℝ) : ℂ :=
  1 / (2 * Real.pi) * gwM (lineS ε y) * (N' : ℂ) ^ lineS ε y * (q₀ : ℂ) ^ (1 - 2 * lineS ε y) *
    (∏ p ∈ M₀.primeFactors, (1 - (p : ℂ) ^ (-(2 * (1 - lineS ε y))))) *
      riemannZeta (2 * (1 - lineS ε y)) * (-1) ^ k

/-- **The separated form of `e2Int`** with the side factors split off. -/
theorem e2Int_sep {q M L₀ : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M) {ξ : DirichletCharacter ℂ q}
    {Φ₁ Φ₂ : ℕ → ℂ} (hξ : ∀ n : ℕ, ξ n = conj (Φ₁ n) * Φ₂ n) (hE : EulerSupp M L₀ ξ)
    {s₁ s₂ : Finset ℕ} (h₁ : s₁ ⊆ L₀.primeFactors) (h₂ : s₂ ⊆ L₀.primeFactors) (N' : ℝ)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {a b q₀ M₀ : ℕ} (hq : q = a * b * q₀)
    (hMpf : M.primeFactors = a.primeFactors ∪ (b.primeFactors ∪ M₀.primeFactors))
    (hd₁ : Disjoint a.primeFactors (b.primeFactors ∪ M₀.primeFactors))
    (hd₂ : Disjoint b.primeFactors M₀.primeFactors) (C : Finset CopPair) (t₁ t₂ y : ℝ) :
    e2Int q M hqM ξ (t₂ - t₁) N' ε s₁ s₂ C y =
      zFac N' ε q₀ M₀ (s₁.card + s₂.card) y * (sideA a ε y * sideA b ε y) *
        gammaFac (1 - lineS ε y) (t₂ - t₁) *
        (∑' d, eD (lineS ε y) d * (conj (rhoD Φ₁ (primeProd s₁) (primeProd s₂) (L := L₀) d t₁) *
          rhoD Φ₂ (primeProd s₁) (primeProd s₂) d t₂)) *
        ∑ c ∈ C.filter (fun c ↦ Nat.Coprime (xc c) L₀),
          ((xc c : ℕ) : ℂ) ^ (-(1 - lineS ε y)) * (conj (lamC Φ₁ t₁ c) * lamC Φ₂ t₂ c) := by
  have hs : (lineS ε y).re < 1 := by rw [lineS_re]; linarith
  have hsep := e2_integrand_sep hqM hξ hE h₁ h₂ N' hs C t₁ t₂
  unfold e2Int
  rw [hsep]
  have hw : 2 * (1 - lineS ε y) ≠ 1 := LFunctionTrivChar_line_ne_one hε2 y
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hw, hMpf,
    prod_union hd₁, prod_union hd₂, hq, Nat.cast_mul, natCast_mul_natCast_cpow, Nat.cast_mul,
    natCast_mul_natCast_cpow]
  unfold zFac sideA
  ring

/-- `e2Line` is continuous in `u`. -/
theorem continuous_e2Line {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M)
    (ξ : DirichletCharacter ℂ q) {N' : ℝ} (hN : 0 < N') {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    {s₁ s₂ : Finset ℕ} (h₁ : s₁ ⊆ M.primeFactors) (h₂ : s₂ ⊆ M.primeFactors) (C : Finset CopPair) :
    Continuous fun u ↦ e2Line q M hqM ξ u N' ε s₁ s₂ C := by
  obtain ⟨K, hK, hb⟩ := norm_e2Int_le hqM ξ hN hε hε2 h₁ h₂ C
  simp only [e2Line_eq_integral hqM ξ _ hN hε hε2]
  have hc := continuous_e2Int hqM ξ hN hε hε2 h₁ h₂ C
  refine continuous_of_dominated (bound := fun y ↦ K * (‖gwM (lineS ε y)‖ * (1 + |y|) ^ 3))
    (fun u ↦ (Continuous.comp (g := fun p : ℝ × ℝ ↦ e2Int q M hqM ξ p.2 N' ε s₁ s₂ C p.1) hc
      (f := fun y : ℝ ↦ (y, u)) (by fun_prop)).aestronglyMeasurable)
    (fun u ↦ Filter.Eventually.of_forall fun y ↦ hb u y)
    ((integrable_norm_gwM_pow ε 3).const_mul K)
    (Filter.Eventually.of_forall fun y ↦
      Continuous.comp (g := fun p : ℝ × ℝ ↦ e2Int q M hqM ξ p.2 N' ε s₁ s₂ C p.1) hc
        (f := fun u : ℝ ↦ (y, u)) (by fun_prop))

end Young.Hybrid
