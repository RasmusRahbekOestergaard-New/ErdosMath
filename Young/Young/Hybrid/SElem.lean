/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.STrunc
import Young.Hybrid.ElemSide

/-!
# The truncated part `S_{≤Y}` and the main terms (Theorem 1.5, stage E2)

For a family `x ∈ Fm` with side values `Φ_x` (completely multiplicative, `|Φ_x(g)|² = 1[(g, q_x k) = 1]`)
and coefficients `β_x`, put `c_x(p) = ∫ β_x(t) λ_{Φ_x, t}(p) dt` and `A(p) = Σ_x c_x(p)`.

* `sTrunc_eq`: the `g`-sum of `S_{≤Y}` at `(a, b)` is the sum in `elem_side`,
  `Σ_g w(g²/(N/ab)) |Σ_{x, (g, q_x k) = 1} c_x(a, b)|²`.
* `bilForm_mainPair`: the bilinear form with kernel `mainPair` (the polar terms of the dual side,
  `pairKernel_split'`) is the main term of `elem_side`.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {ι : Type*}

/-- The side coefficient `c_x(p) = ∫ β_x λ_{Φ_x}(p)`. -/
noncomputable def sideC (β : ι → ℝ → ℂ) (Φ : ι → ℕ → ℂ) (x : ι) (p : ℕ × ℕ) : ℂ :=
  ∫ t, β x t * lamF (Φ x) t p

theorem lamF_diag (Φ : ℕ → ℂ) (t : ℝ) (g : ℕ) : lamF Φ t (g, g) = Φ g * conj (Φ g) := by
  unfold lamF; simp

theorem sideC_mul {β : ι → ℝ → ℂ} {Φ : ι → ℕ → ℂ} (hΦ : ∀ x m n, Φ x (m * n) = Φ x m * Φ x n)
    (x : ι) {g a b : ℕ} (hg : g ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    sideC β Φ x (g * a, g * b) = (Φ x g * conj (Φ x g)) * sideC β Φ x (a, b) := by
  unfold sideC
  rw [← integral_const_mul]
  congr 1; funext t
  rw [lamF_mul (hΦ x) t hg hg ha hb, lamF_diag]; ring

open scoped Classical in
theorem sTrunc_eq (Fm : Finset ι) (β : ι → ℝ → ℂ) (Φ : ι → ℕ → ℂ) (qx : ι → ℕ) (k : ℕ)
    (hΦ : ∀ x m n, Φ x (m * n) = Φ x m * Φ x n)
    (hΦ2 : ∀ x g, Φ x g * conj (Φ x g) = if Nat.Coprime g (qx x * k) then 1 else 0)
    {N : ℝ} (hN : 0 < N) {p : ℕ × ℕ} (h1 : 0 < p.1) (h2 : 0 < p.2) (j : ℕ) :
    sInfTermA (fun p ↦ ∑ x ∈ Fm, sideC β Φ x p) N ((j + 1) * p.1 - 1, (j + 1) * p.2 - 1) =
      lgw ((((j + 1 : ℕ) : ℝ) ^ 2) / (N / (p.1 * p.2 : ℕ))) *
        ‖∑ x ∈ Fm with Nat.Coprime (j + 1) (qx x * k), sideC β Φ x p‖ ^ 2 := by
  unfold sInfTermA
  have a1 : 0 < (j + 1) * p.1 := by positivity
  have a2 : 0 < (j + 1) * p.2 := by positivity
  simp only [Nat.sub_add_cancel a1, Nat.sub_add_cancel a2]
  congr 1
  · congr 1
    have : (0 : ℝ) < p.1 := by exact_mod_cast h1
    have : (0 : ℝ) < p.2 := by exact_mod_cast h2
    push_cast
    field_simp
  · congr 2
    rw [sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sideC_mul hΦ x (Nat.succ_ne_zero j) h1.ne' h2.ne', hΦ2]
    split_ifs <;> simp

/-- The weight of the polar main term. -/
noncomputable def mainW (M : ℕ) (N : ℝ) (c : CopPair) : ℂ :=
  gwM ((1 / 2 : ℝ) : ℂ) * (((N / xc c : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
    (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2

theorem mainPair_eq {M : ℕ} {ξ : DirichletCharacter ℂ M} {Φ₁ Φ₂ : ℕ → ℂ}
    (hξ : ∀ n : ℕ, ξ n = conj (Φ₁ n) * Φ₂ n) (t₁ t₂ N Y : ℝ) :
    mainPair ξ (t₂ - t₁) N Y =
      ∑ c ∈ copLe Y, mainW M N c * (conj (lamC Φ₁ t₁ c) * lamC Φ₂ t₂ c) := by
  unfold mainPair
  refine sum_congr rfl fun c _ ↦ ?_
  rw [pairCoef_eq_pcoef, pcoef_eq_lamF hξ t₁ t₂ (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)]
  unfold mainW lamC
  ring

theorem bilForm_mainPair (Fm : Finset ι) {β : ι → ℝ → ℂ} (hβ : BetaOK β) (Φ : ι → ℕ → ℂ)
    (M : ι → ι → ℕ) (ξ : (x₁ x₂ : ι) → DirichletCharacter ℂ (M x₁ x₂))
    (hξ : ∀ x₁ x₂ (n : ℕ), ξ x₁ x₂ n = conj (Φ x₁ n) * Φ x₂ n) (N Y : ℝ) :
    bilForm Fm Fm (fun x₁ t₁ x₂ t₂ ↦ mainPair (ξ x₁ x₂) (t₂ - t₁) N Y) β β =
      ∑ x₁ ∈ Fm, ∑ x₂ ∈ Fm, ∑ c ∈ copLe Y, mainW (M x₁ x₂) N c *
        (conj (sideC β Φ x₁ (c.1.1 + 1, c.1.2 + 1)) * sideC β Φ x₂ (c.1.1 + 1, c.1.2 + 1)) := by
  have e : (fun x₁ t₁ x₂ t₂ ↦ mainPair (ξ x₁ x₂) (t₂ - t₁) N Y) = fun x₁ t₁ x₂ t₂ ↦
      ∑ c ∈ copLe Y, mainW (M x₁ x₂) N c * (conj (lamC (Φ x₁) t₁ c) * lamC (Φ x₂) t₂ c) := by
    funext x₁ t₁ x₂ t₂
    exact mainPair_eq (hξ x₁ x₂) t₁ t₂ N Y
  rw [e, bilForm_base' (copLe Y) (fun x₁ x₂ c ↦ mainW (M x₁ x₂) N c)
    (fun x c ↦ continuous_lamC (Φ x) c) (fun x c ↦ continuous_lamC (Φ x) c) hβ hβ]
  rfl

/-- The coprime pairs `(a, b)`, `ab ≤ Y`, as pairs of positive integers. -/
noncomputable def psetY (Y : ℝ) : Finset (ℕ × ℕ) :=
  (copLe Y).image fun c ↦ (c.1.1 + 1, c.1.2 + 1)

theorem copPair_succ_injective : Function.Injective fun c : CopPair ↦ (c.1.1 + 1, c.1.2 + 1) := by
  intro c c' h
  simp only [Prod.mk.injEq, add_left_inj] at h
  exact Subtype.ext (Prod.ext h.1 h.2)

theorem mem_psetY {Y : ℝ} {p : ℕ × ℕ} (hp : p ∈ psetY Y) :
    0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧ ((p.1 * p.2 : ℕ) : ℝ) ≤ Y := by
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hp
  exact ⟨Nat.succ_pos _, Nat.succ_pos _, c.2, by
    have := mem_copLe.1 hc; unfold xc at this; exact_mod_cast this⟩

/-- The main term of `elem_side` over `psetY Y` is the bilinear form of `mainPair`. -/
theorem elemMain_eq (Fm : Finset ι) (β : ι → ℝ → ℂ) (Φ : ι → ℕ → ℂ) (qx : ι → ℕ) (k : ℕ)
    (M : ι → ι → ℕ) (hM : ∀ x₁ x₂, (M x₁ x₂).primeFactors = (qx x₁ * qx x₂ * k).primeFactors)
    (N Y : ℝ) :
    ∑ p ∈ psetY Y, ∑ x₁ ∈ Fm, ∑ x₂ ∈ Fm, conj (sideC β Φ x₁ p) * sideC β Φ x₂ p *
        (gwM ((1 / 2 : ℝ) : ℂ) * (((N / (p.1 * p.2 : ℕ) : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
          (∏ r ∈ (qx x₁ * qx x₂ * k).primeFactors, (1 - (r : ℂ)⁻¹)) / 2) =
      ∑ x₁ ∈ Fm, ∑ x₂ ∈ Fm, ∑ c ∈ copLe Y, mainW (M x₁ x₂) N c *
        (conj (sideC β Φ x₁ (c.1.1 + 1, c.1.2 + 1)) * sideC β Φ x₂ (c.1.1 + 1, c.1.2 + 1)) := by
  unfold psetY
  rw [sum_image fun c _ c' _ h ↦ copPair_succ_injective h]
  rw [sum_comm, sum_congr rfl fun x₁ _ ↦ sum_comm]
  refine sum_congr rfl fun x₁ _ ↦ sum_congr rfl fun x₂ _ ↦ sum_congr rfl fun c _ ↦ ?_
  unfold mainW xc
  rw [hM]
  ring

end Young.Hybrid
