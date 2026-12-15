/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.HybridSieve

/-!
# Young's hybrid large sieve: definitions and statements

M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024),
arXiv 2208.03358. For `Q, T, N ≥ 1` (reals) and an integer `k ≥ 1`, Young's norm (1.3) is

`Δ(Q, k, T, N) = max_{‖α‖ = 1} ∫_{T/2 ≤ |t| ≤ T} ∑*_{Q/2 < q ≤ Q, (q,k)=1} ∑_{θ mod k}
    |∑_{N/2 < ab ≤ N, (a,b)=1} α_{a,b} λ_{χθ,t}(a, b)|² dt`,
`λ_{ψ,t}(a, b) = ψ(a) \bar ψ(b) (a/b)^{it}`,

`χ` running over the primitive characters mod `q`. We never take the maximum: `YoungBound Q k T N D`
says `Δ(Q, k, T, N) ≤ D`, that is, the integral is at most `D ‖α‖²` for every `α`. The maxima
`Δ'` (1.8) and `\bar Δ` (1.9) of the paper become hypotheses of the same shape
(`DeltaPrimeBound`, `DeltaPrimeBarBound`), so no supremum (and no boundedness proof) is needed.

The arXiv text prints the `t`-range of (1.3) both as `T/2 ≤ t ≤ T` and `|t| ≤ T`; we use the dyadic
range `T/2 ≤ |t| ≤ T`.

* `Young.Hybrid.Theorem11`: Young's Theorem 1.1, `Δ ≪_ε (QkTN)^ε (Q²kT + N)`.
* `Young.Hybrid.Theorem15`, `Young.Hybrid.Theorem16`: the two recursive estimates (Theorems 1.5
  and 1.6), from which the paper deduces Theorem 1.1 in its Section 2.
-/

open Finset

namespace Young.Hybrid

/-- The pairs `(a, b)` with `(a, b) = 1` and `N/2 < ab ≤ N`. -/
noncomputable def pairs (N : ℝ) : Finset (ℕ × ℕ) :=
  ((Icc 1 ⌊N⌋₊) ×ˢ (Icc 1 ⌊N⌋₊)).filter fun p ↦
    Nat.Coprime p.1 p.2 ∧ N / 2 < ((p.1 * p.2 : ℕ) : ℝ) ∧ ((p.1 * p.2 : ℕ) : ℝ) ≤ N

/-- The moduli `Q/2 < q ≤ Q` with `(q, k) = 1`. -/
noncomputable def moduli (Q : ℝ) (k : ℕ) : Finset ℕ :=
  (Icc 1 ⌊Q⌋₊).filter fun q ↦ Q / 2 < (q : ℝ) ∧ Nat.Coprime q k

/-- `λ_{χθ,t}(a, b) = χθ(a) \bar{χθ(b)} (a/b)^{it}`, with `(a/b)^{it} = e^{it(log a − log b)}`
(`a, b ≥ 1` on `pairs N`). -/
noncomputable def lam {q k : ℕ} (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k)
    (t : ℝ) (p : ℕ × ℕ) : ℂ :=
  χ p.1 * θ p.1 * (starRingEnd ℂ) (χ p.2 * θ p.2) *
    Complex.exp ((t * (Real.log p.1 - Real.log p.2) : ℝ) * Complex.I)

/-- The dyadic range `T/2 ≤ |t| ≤ T`. -/
def dyadic (T : ℝ) : Set ℝ := {t | T / 2 ≤ |t| ∧ |t| ≤ T}

/-- A choice of characters `θ` mod each `k`: all of them (`allΘ`, Young's (1.3)) or the primitive
ones (`primΘ`, Young's (5.7)). -/
abbrev ThetaSel := ∀ k : ℕ, DirichletCharacter ℂ k → Prop

/-- All characters `θ` mod `k`. -/
def allΘ : ThetaSel := fun _ _ ↦ True

/-- The primitive characters `θ` mod `k`. -/
def primΘ : ThetaSel := fun _ θ ↦ θ.IsPrimitive

open scoped Classical in
/-- `λ_{χθ,t}` when `θ` is selected by `Θ`, and `0` otherwise. -/
noncomputable def lamΘ (Θ : ThetaSel) {q k : ℕ} (χ : DirichletCharacter ℂ q)
    (θ : DirichletCharacter ℂ k) (t : ℝ) (p : ℕ × ℕ) : ℂ :=
  if Θ k θ then lam χ θ t p else 0

open scoped Classical in
/-- Young's quadratic form (1.3), with the characters `θ` selected by `Θ`. -/
noncomputable def youngSum (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) : ℝ :=
  ∫ t in dyadic T, ∑ q ∈ moduli Q k, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∑ θ : DirichletCharacter ℂ k, ‖∑ p ∈ pairs N, α p * lamΘ Θ χ θ t p‖ ^ 2

open scoped Classical in
/-- Young's quadratic form (1.3) over all `θ`, written without `lamΘ`. -/
noncomputable def youngSumAll (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) : ℝ :=
  ∫ t in dyadic T, ∑ q ∈ moduli Q k, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∑ θ : DirichletCharacter ℂ k, ‖∑ p ∈ pairs N, α p * lam χ θ t p‖ ^ 2

/-- `Δ_Θ(Q, k, T, N) ≤ D`; `Δ = Δ_{allΘ}` is Young's norm. -/
def YoungBound (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (T N D : ℝ) : Prop :=
  ∀ α : ℕ × ℕ → ℂ, youngSum Θ Q k T N α ≤ D * ∑ p ∈ pairs N, ‖α p‖ ^ 2

/-- **Young's Theorem 1.1**: `Δ(Q, k, T, N) ≪_ε (QkTN)^ε (Q²kT + N)`. -/
def Theorem11 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N →
    YoungBound allΘ Q k T N (C * (Q * k * T * N) ^ ε * (Q ^ 2 * k * T + N))

/-- `Δ'(Q, k, T, N) ≤ D` (1.8): `X Δ(R, ℓ, U, N/C) ≤ D` whenever `X, R, U, C ≥ 1`, `ℓ ≥ 1`,
`X R² ℓ U ≤ Q² k T` and `X ≤ C`. -/
def DeltaPrimeBound (Q : ℝ) (k : ℕ) (T N D : ℝ) : Prop :=
  ∀ (X R U C : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ C → 1 ≤ ℓ →
    X * R ^ 2 * ℓ * U ≤ Q ^ 2 * k * T → X ≤ C → YoungBound allΘ R ℓ U (N / C) (D / X)

/-- `\bar{Δ'}(Q, k, T, N) ≤ D` (1.9 applied to 1.8), with the window `W = (Q²kTN)^ε`:
`Δ'(R, k, U, M) ≤ D` for `Q ≤ R ≤ QW`, `T ≤ U ≤ TW`, `N ≤ M ≤ NW`. -/
def DeltaPrimeBarBound (ε Q : ℝ) (k : ℕ) (T N D : ℝ) : Prop :=
  ∀ R U M : ℝ, Q ≤ R → R ≤ Q * (Q ^ 2 * k * T * N) ^ ε → T ≤ U → U ≤ T * (Q ^ 2 * k * T * N) ^ ε →
    N ≤ M → M ≤ N * (Q ^ 2 * k * T * N) ^ ε → DeltaPrimeBound R k U M D

/-- **Young's Theorem 1.5** (functional-equation side): if `N ≥ Q²kT (QkT)^{−ε}` then
`Δ(Q, k, T, N) ≪ (QkTN)^ε [N + (N/(Q²kT)) \bar{Δ'}(Q, k, T, Q⁴k²T²/N)]`. -/
def Theorem15 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N →
    Q ^ 2 * k * T * (Q * k * T) ^ (-ε) ≤ N → ∀ D : ℝ, 0 ≤ D →
      DeltaPrimeBarBound ε Q k T (Q ^ 4 * k ^ 2 * T ^ 2 / N) D →
        YoungBound allΘ Q k T N (C * (Q * k * T * N) ^ ε * (N + N / (Q ^ 2 * k * T) * D))

/-- **Young's Theorem 1.6** (family-average side): if `Q²kT ≥ N (QkT)^{−ε}` then
`Δ(Q, k, T, N) ≪ (QkTN)^ε [Q²kT + (Q²kT/N) \bar{Δ'}(N/(kQT), k, T, N)]`. -/
def Theorem16 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N →
    N * (Q * k * T) ^ (-ε) ≤ Q ^ 2 * k * T → ∀ D : ℝ, 0 ≤ D →
      DeltaPrimeBarBound ε (N / (k * Q * T)) k T N D →
        YoungBound allΘ Q k T N (C * (Q * k * T * N) ^ ε * (Q ^ 2 * k * T + Q ^ 2 * k * T / N * D))

/-- Theorem 1.5 in the range `Q²kT ≤ N`, which is all the bootstrap uses (`theorem15'_of_theorem15`). -/
def Theorem15' (Θ : ThetaSel) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N →
    Q ^ 2 * k * T ≤ N → ∀ D : ℝ, 0 ≤ D →
      DeltaPrimeBarBound ε Q k T (Q ^ 4 * k ^ 2 * T ^ 2 / N) D →
        YoungBound Θ Q k T N (C * (Q * k * T * N) ^ ε * (N + N / (Q ^ 2 * k * T) * D))

/-- Theorem 1.6 in the range `N ≤ Q²kT`, which is all the bootstrap uses (`theorem16'_of_theorem16`).
Young's Section 5.5 works under `Q²kT ≫ N^{1-ε}`, which this range satisfies. -/
def Theorem16' (Θ : ThetaSel) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N →
    N ≤ Q ^ 2 * k * T → ∀ D : ℝ, 0 ≤ D →
      DeltaPrimeBarBound ε (N / (k * Q * T)) k T N D →
        YoungBound Θ Q k T N (C * (Q * k * T * N) ^ ε * (Q ^ 2 * k * T + Q ^ 2 * k * T / N * D))

theorem rpow_neg_le_one {Q T : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T) {ε : ℝ}
    (hε : 0 < ε) : (Q * k * T) ^ (-ε) ≤ 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 ≤ Q * k * T :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hQ hk') hT
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)

theorem theorem15'_of_theorem15 (h : Theorem15) : Theorem15' allΘ := by
  intro ε hε
  obtain ⟨C, hC, hb⟩ := h ε hε
  refine ⟨C, hC, fun Q T N k hQ hk hT hN hAN ↦ hb Q T N k hQ hk hT hN ?_⟩
  have := rpow_neg_le_one hQ hk hT hε
  have hA : 0 ≤ Q ^ 2 * k * T := by positivity
  nlinarith

theorem theorem16'_of_theorem16 (h : Theorem16) : Theorem16' allΘ := by
  intro ε hε
  obtain ⟨C, hC, hb⟩ := h ε hε
  refine ⟨C, hC, fun Q T N k hQ hk hT hN hNA ↦ hb Q T N k hQ hk hT hN ?_⟩
  have := rpow_neg_le_one hQ hk hT hε
  nlinarith

end Young.Hybrid
