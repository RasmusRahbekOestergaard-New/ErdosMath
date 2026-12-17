/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SInf
import Young.Hybrid.Tail

/-!
# Truncating the dual quadratic form (Theorem 1.5, stage E2)

* `bilForm_base'`: `bilForm` of `Σ_c f(j₁, j₂, c) \bar Λ₁ Λ₂` (weights depending on the indices).
* `SideSieve.split`: a side sieve for a family from side sieves for the two halves of a split
  (used for the parity split).
* `trunc_le`: `Σ_{(a,b) ∈ pairs N} |A(a,b)|² ≤ S_∞ - S_{≤Y}`, where
  `S_∞ = Σ_{m,n ≥ 1} w(mn/N) |A(m,n)|²` and `S_{≤Y} = Σ_{(a,b) coprime, ab ≤ Y} Σ_{g ≥ 1}
  w(g²ab/N) |A(ga, gb)|²`, for `Y < N/2` (`w ≥ 1` on `[1/2, 1]`).
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {ι ι₁ ι₂ : Type*} {J₁ : Finset ι₁} {J₂ : Finset ι₂}

theorem bilForm_base' {κ : Type*} (P : Finset κ) (f : ι₁ → ι₂ → κ → ℂ) {Λ₁ : ι₁ → ℝ → κ → ℂ}
    {Λ₂ : ι₂ → ℝ → κ → ℂ} (hΛ₁ : ∀ j c, Continuous fun t ↦ Λ₁ j t c)
    (hΛ₂ : ∀ j c, Continuous fun t ↦ Λ₂ j t c) {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ}
    (h₁ : BetaOK β₁) (h₂ : BetaOK β₂) :
    bilForm J₁ J₂ (fun j₁ t₁ j₂ t₂ ↦ ∑ c ∈ P, f j₁ j₂ c * (conj (Λ₁ j₁ t₁ c) * Λ₂ j₂ t₂ c)) β₁ β₂ =
      ∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂, ∑ c ∈ P, f j₁ j₂ c *
        (conj (∫ t, β₁ j₁ t * Λ₁ j₁ t c) * ∫ t, β₂ j₂ t * Λ₂ j₂ t c) := by
  unfold bilForm
  refine sum_congr rfl fun j₁ _ ↦ sum_congr rfl fun j₂ _ ↦ ?_
  have := bilForm_base (J₁ := {j₁}) (J₂ := {j₂}) P (f j₁ j₂) hΛ₁ hΛ₂ h₁ h₂
  simpa only [bilForm, sideSum, sum_singleton] using this

theorem SideSieve.split {κ : Type*} {J : Finset ι} {S : Set ℝ} {Λ : ι → ℝ → κ → ℂ}
    {P : Finset κ} (π : ι → Prop) [DecidablePred π] {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (h₁ : SideSieve (J.filter π) S Λ P D₁) (h₂ : SideSieve (J.filter fun j ↦ ¬ π j) S Λ P D₂) :
    SideSieve J S Λ P (2 * D₁ + 2 * D₂) := by
  intro β hβ
  have e : ∀ c, sideSum J β Λ c = sideSum (J.filter π) β Λ c +
      sideSum (J.filter fun j ↦ ¬ π j) β Λ c := fun c ↦ by
    unfold sideSum; rw [sum_filter_add_sum_filter_not]
  have en : bnrm J β ^ 2 = bnrm (J.filter π) β ^ 2 + bnrm (J.filter fun j ↦ ¬ π j) β ^ 2 := by
    rw [bnrm_sq, bnrm_sq, bnrm_sq, sum_filter_add_sum_filter_not]
  have a := h₁ β hβ
  have b := h₂ β hβ
  have n₁ := sq_nonneg (bnrm (J.filter π) β)
  have n₂ := sq_nonneg (bnrm (J.filter fun j ↦ ¬ π j) β)
  calc ∑ c ∈ P, ‖sideSum J β Λ c‖ ^ 2 ≤ ∑ c ∈ P, (2 * ‖sideSum (J.filter π) β Λ c‖ ^ 2 +
        2 * ‖sideSum (J.filter fun j ↦ ¬ π j) β Λ c‖ ^ 2) := by
        refine sum_le_sum fun c _ ↦ ?_
        rw [e]
        have := norm_add_le (sideSum (J.filter π) β Λ c) (sideSum (J.filter fun j ↦ ¬ π j) β Λ c)
        have h0 := norm_nonneg (sideSum J β Λ c)
        nlinarith [sq_nonneg (‖sideSum (J.filter π) β Λ c‖ -
          ‖sideSum (J.filter fun j ↦ ¬ π j) β Λ c‖), norm_nonneg (sideSum (J.filter π) β Λ c +
          sideSum (J.filter fun j ↦ ¬ π j) β Λ c)]
    _ = 2 * ∑ c ∈ P, ‖sideSum (J.filter π) β Λ c‖ ^ 2 +
        2 * ∑ c ∈ P, ‖sideSum (J.filter fun j ↦ ¬ π j) β Λ c‖ ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ _ := by rw [en]; nlinarith

/-- The terms of `S_∞`. -/
noncomputable def sInfTermA (A : ℕ × ℕ → ℂ) (N : ℝ) (i : ℕ × ℕ) : ℝ :=
  lgw ((((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ)) / N) * ‖A (i.1 + 1, i.2 + 1)‖ ^ 2

theorem summable_sInfTermA {A : ℕ × ℕ → ℂ} {R : ℝ} (hA : ∀ p, ‖A p‖ ≤ R) {N : ℝ} (hN : 0 < N) :
    Summable (sInfTermA A N) := by
  have h0 : ∀ i, 0 ≤ sInfTermA A N i := by
    intro i
    unfold sInfTermA
    have := lgw_pos (((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ) / N)
    positivity
  refine Summable.of_nonneg_of_le h0 (fun i ↦ ?_) ((summable_lgw_pairs hN).mul_right (R ^ 2))
  unfold sInfTermA
  have := lgw_pos (((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ) / N)
  gcongr
  exact hA _

/-- **`S ≤ S_∞ − S_{≤Y}`.** -/
theorem trunc_le (A : ℕ × ℕ → ℂ) {R : ℝ} (hA : ∀ p, ‖A p‖ ≤ R) {N Y : ℝ} (hN : 0 < N)
    (hY : Y < N / 2) (Pset : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ Pset, 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧ ((p.1 * p.2 : ℕ) : ℝ) ≤ Y) :
    ∑ p ∈ pairs N, ‖A p‖ ^ 2 ≤ ∑' i, sInfTermA A N i -
      ∑ p ∈ Pset, ∑' j : ℕ, sInfTermA A N ((j + 1) * p.1 - 1, (j + 1) * p.2 - 1) := by
  set f := sInfTermA A N
  have hf := summable_sInfTermA hA hN
  have hf0 : ∀ i, 0 ≤ f i := fun i ↦ by
    simp only [f, sInfTermA]
    have := lgw_pos (((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ) / N); positivity
  set e : (pairs N) ⊕ (Pset × ℕ) → ℕ × ℕ := fun s ↦ match s with
    | .inl p => (p.1.1 - 1, p.1.2 - 1)
    | .inr x => ((x.2 + 1) * x.1.1.1 - 1, (x.2 + 1) * x.1.1.2 - 1)
  have hpN : ∀ p ∈ pairs N, 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
      N / 2 < ((p.1 * p.2 : ℕ) : ℝ) := by
    intro p hp
    simp only [pairs, mem_filter, mem_product, mem_Icc] at hp
    exact ⟨by omega, by omega, hp.2.1, hp.2.2.1⟩
  have key : ∀ {a b a' b' g : ℕ}, Nat.Coprime a b → Nat.Coprime a' b' → 0 < a' → 0 < b' →
      a = g * a' → b = g * b' → g = 1 := by
    intro a b a' b' g h h' ha hb e1 e2
    subst e1 e2
    have := Nat.Coprime.coprime_mul_right (Nat.Coprime.coprime_mul_right_right h)
    rw [Nat.coprime_self] at this
    exact this
  have he : Function.Injective e := by
    rintro (⟨p, hp⟩ | ⟨⟨p, hp⟩, j⟩) (⟨p', hp'⟩ | ⟨⟨p', hp'⟩, j'⟩) h <;>
      simp only [e, Prod.mk.injEq] at h
    · obtain ⟨a1, a2, -⟩ := hpN p hp
      obtain ⟨b1, b2, -⟩ := hpN p' hp'
      have : p = p' := Prod.ext (by omega) (by omega)
      subst this; rfl
    · exfalso
      obtain ⟨a1, a2, ac, aN⟩ := hpN p hp
      obtain ⟨b1, b2, bc, bY⟩ := hP p' hp'
      have h1 : p.1 = (j' + 1) * p'.1 := by
        have : 0 < (j' + 1) * p'.1 := by positivity
        omega
      have h2 : p.2 = (j' + 1) * p'.2 := by
        have : 0 < (j' + 1) * p'.2 := by positivity
        omega
      have hg := key ac bc b1 b2 h1 h2
      rw [hg, one_mul] at h1 h2
      rw [h1, h2] at aN
      linarith
    · exfalso
      obtain ⟨a1, a2, ac, aN⟩ := hpN p' hp'
      obtain ⟨b1, b2, bc, bY⟩ := hP p hp
      have h1 : p'.1 = (j + 1) * p.1 := by
        have : 0 < (j + 1) * p.1 := by positivity
        omega
      have h2 : p'.2 = (j + 1) * p.2 := by
        have : 0 < (j + 1) * p.2 := by positivity
        omega
      have hg := key ac bc b1 b2 h1 h2
      rw [hg, one_mul] at h1 h2
      rw [h1, h2] at aN
      linarith
    · obtain ⟨a1, a2, ac, -⟩ := hP p hp
      obtain ⟨b1, b2, bc, -⟩ := hP p' hp'
      have h1 : (j + 1) * p.1 = (j' + 1) * p'.1 := by
        have : 0 < (j + 1) * p.1 := by positivity
        have : 0 < (j' + 1) * p'.1 := by positivity
        omega
      have h2 : (j + 1) * p.2 = (j' + 1) * p'.2 := by
        have : 0 < (j + 1) * p.2 := by positivity
        have : 0 < (j' + 1) * p'.2 := by positivity
        omega
      have g1 : Nat.gcd ((j + 1) * p.1) ((j + 1) * p.2) = j + 1 := by
        rw [Nat.gcd_mul_left, ac, mul_one]
      have g2 : Nat.gcd ((j' + 1) * p'.1) ((j' + 1) * p'.2) = j' + 1 := by
        rw [Nat.gcd_mul_left, bc, mul_one]
      rw [h1, h2, g2] at g1
      have hj : j = j' := by omega
      subst hj
      have e1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) h1
      have e2 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) h2
      have : p = p' := Prod.ext e1 e2
      subst this; rfl
  have hfe : Summable (f ∘ e) := hf.comp_injective he
  have hle := hfe.tsum_le_tsum_of_inj e he (fun c _ ↦ hf0 c) (fun _ ↦ le_rfl) hf
  have hs := Summable.tsum_sum (hfe.comp_injective Sum.inl_injective)
    (hfe.comp_injective Sum.inr_injective)
  simp only [Function.comp_apply] at hs
  rw [hs] at hle
  have hp := Summable.tsum_prod (hfe.comp_injective Sum.inr_injective)
  simp only [Function.comp_apply] at hp
  rw [tsum_fintype, hp] at hle
  simp only [e] at hle
  rw [Finset.sum_coe_sort (pairs N) (fun p ↦ f (p.1 - 1, p.2 - 1)),
    Finset.tsum_subtype Pset (fun p ↦ ∑' j : ℕ, f ((j + 1) * p.1 - 1, (j + 1) * p.2 - 1))] at hle
  have hpairs : ∑ p ∈ pairs N, ‖A p‖ ^ 2 ≤ ∑ p ∈ pairs N, f (p.1 - 1, p.2 - 1) := by
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨a1, a2, -, aN⟩ := hpN p hp
    simp only [pairs, mem_filter] at hp
    simp only [f, sInfTermA, Nat.sub_add_cancel a1, Nat.sub_add_cancel a2]
    have hl : 1 ≤ lgw (((p.1 : ℝ)) * ((p.2 : ℝ)) / N) := by
      refine one_le_lgw ?_ ?_
      · rw [le_div_iff₀ hN]; push_cast at aN; linarith
      · rw [div_le_one hN]; exact_mod_cast hp.2.2.2
    have : (p.1, p.2) = p := rfl
    rw [this]
    nlinarith [sq_nonneg ‖A p‖]
  linarith

end Young.Hybrid
