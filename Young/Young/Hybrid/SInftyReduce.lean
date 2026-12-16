/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SInftyLine

/-!
# Reduced pairs in the shifted part of `O₊` (blueprint, Prop. 5.5, Step 8)

In the Möbius expansion the pairs satisfy `g₁e₁ ∣ a₁, a₂` and `g₂e₂ ∣ b₁, b₂`. Writing
`x = (g₁u₁, g₂u₂)`, `y = (g₁v₁, g₂v₂)` with reduced pairs `u, v ∈ pairs(N/(g₁g₂))`
(`sum_pairs_div_eq`), the cross terms become `m₁ = u₁v₂`, `m₂ = v₁u₂`, exactly the cross terms of
the pairs `u, v`. The integrand `H_∞` is then a sum of bilinear forms in the reduced coefficients
`A_u = 1[e₁ ∣ u₁, e₂ ∣ u₂, (g₁u₁, g₂u₂) ∈ pairs N] α_{(g₁u₁, g₂u₂)}` (`hTot_eq_reduced`).
-/

open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid

/-- `(g₁u₁, g₂u₂)`. -/
def liftPair (g₁ g₂ : ℕ) (u : ℕ × ℕ) : ℕ × ℕ := (g₁ * u.1, g₂ * u.2)

open scoped Classical in
/-- The reduced coefficients `A_u = 1[e₁ ∣ u₁, e₂ ∣ u₂, (g₁u₁, g₂u₂) ∈ pairs N] α_{(g₁u₁, g₂u₂)}`. -/
noncomputable def redCoeff (N : ℝ) (α : ℕ × ℕ → ℂ) (g₁ g₂ e₁ e₂ : ℕ) (u : ℕ × ℕ) : ℂ :=
  if e₁ ∣ u.1 ∧ e₂ ∣ u.2 ∧ liftPair g₁ g₂ u ∈ pairs N then α (liftPair g₁ g₂ u) else 0

theorem mem_pairs_iff {N : ℝ} {x : ℕ × ℕ} :
    x ∈ pairs N ↔ (1 ≤ x.1 ∧ x.1 ≤ ⌊N⌋₊) ∧ (1 ≤ x.2 ∧ x.2 ≤ ⌊N⌋₊) ∧ Nat.Coprime x.1 x.2 ∧
      N / 2 < ((x.1 * x.2 : ℕ) : ℝ) ∧ ((x.1 * x.2 : ℕ) : ℝ) ≤ N := by
  unfold pairs
  rw [mem_filter, mem_product, mem_Icc, mem_Icc]
  tauto

theorem reduce_mem_pairs {N : ℝ} {g₁ g₂ : ℕ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) {x : ℕ × ℕ}
    (hx : x ∈ pairs N) (h₁ : g₁ ∣ x.1) (h₂ : g₂ ∣ x.2) :
    (x.1 / g₁, x.2 / g₂) ∈ pairs (N / (g₁ * g₂)) := by
  obtain ⟨⟨hx1, -⟩, ⟨hx2, -⟩, hc, hlo, hhi⟩ := mem_pairs_iff.1 hx
  have e1 : x.1 = g₁ * (x.1 / g₁) := (Nat.mul_div_cancel' h₁).symm
  have e2 : x.2 = g₂ * (x.2 / g₂) := (Nat.mul_div_cancel' h₂).symm
  have hg : (0 : ℝ) < g₁ * g₂ := by
    have : 0 < g₁ * g₂ := Nat.pos_of_ne_zero (mul_ne_zero hg₁ hg₂)
    exact_mod_cast this
  have hu1 : 1 ≤ x.1 / g₁ := Nat.div_pos (Nat.le_of_dvd hx1 h₁) (Nat.pos_of_ne_zero hg₁)
  have hu2 : 1 ≤ x.2 / g₂ := Nat.div_pos (Nat.le_of_dvd hx2 h₂) (Nat.pos_of_ne_zero hg₂)
  have hprod : ((x.1 * x.2 : ℕ) : ℝ) = (g₁ * g₂) * (((x.1 / g₁) * (x.2 / g₂) : ℕ) : ℝ) := by
    conv_lhs => rw [e1, e2]
    push_cast; ring
  have hlo' : N / (g₁ * g₂) / 2 < (((x.1 / g₁) * (x.2 / g₂) : ℕ) : ℝ) := by
    rw [hprod] at hlo
    rw [div_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hhi' : (((x.1 / g₁) * (x.2 / g₂) : ℕ) : ℝ) ≤ N / (g₁ * g₂) := by
    rw [hprod] at hhi
    rw [le_div_iff₀ hg]
    linarith
  refine mem_pairs_iff.2 ⟨⟨hu1, Nat.le_floor ?_⟩, ⟨hu2, Nat.le_floor ?_⟩, ?_, hlo', hhi'⟩
  · refine le_trans ?_ hhi'
    have : x.1 / g₁ ≤ (x.1 / g₁) * (x.2 / g₂) := Nat.le_mul_of_pos_right _ hu2
    exact_mod_cast this
  · refine le_trans ?_ hhi'
    have : x.2 / g₂ ≤ (x.1 / g₁) * (x.2 / g₂) := Nat.le_mul_of_pos_left _ hu1
    exact_mod_cast this
  · exact Nat.Coprime.coprime_div_left (Nat.Coprime.coprime_div_right hc h₂) h₁

open scoped Classical in
/-- **Reduced pairs**: `Σ_{x ∈ pairs N} 1[g₁e₁ ∣ a, g₂e₂ ∣ b] f(x) =
Σ_{u ∈ pairs(N/(g₁g₂))} 1[e₁ ∣ u₁, e₂ ∣ u₂, (g₁u₁, g₂u₂) ∈ pairs N] f(g₁u₁, g₂u₂)`. -/
theorem sum_pairs_div_eq {N : ℝ} {g₁ g₂ e₁ e₂ : ℕ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (f : ℕ × ℕ → ℂ) :
    ∑ x ∈ pairs N, (if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then f x else 0) =
      ∑ u ∈ pairs (N / (g₁ * g₂)),
        if e₁ ∣ u.1 ∧ e₂ ∣ u.2 ∧ liftPair g₁ g₂ u ∈ pairs N then f (liftPair g₁ g₂ u) else 0 := by
  refine sum_bij_ne_zero (fun x _ _ ↦ (x.1 / g₁, x.2 / g₂)) ?_ ?_ ?_ ?_
  · intro x hx hne
    have h : g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 := by by_contra h; exact hne (if_neg h)
    exact reduce_mem_pairs hg₁ hg₂ hx ((Dvd.intro e₁ rfl).trans h.1) ((Dvd.intro e₂ rfl).trans h.2)
  · intro x _ hne x' _ hne' heq
    have h : g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 := by by_contra h; exact hne (if_neg h)
    have h' : g₁ * e₁ ∣ x'.1 ∧ g₂ * e₂ ∣ x'.2 := by by_contra h; exact hne' (if_neg h)
    simp only [Prod.mk.injEq] at heq
    have a1 := Nat.mul_div_cancel' ((Dvd.intro e₁ rfl).trans h.1)
    have a2 := Nat.mul_div_cancel' ((Dvd.intro e₂ rfl).trans h.2)
    have b1 := Nat.mul_div_cancel' ((Dvd.intro e₁ rfl).trans h'.1)
    have b2 := Nat.mul_div_cancel' ((Dvd.intro e₂ rfl).trans h'.2)
    refine Prod.ext ?_ ?_
    · rw [← a1, ← b1, heq.1]
    · rw [← a2, ← b2, heq.2]
  · intro u hu hne
    have h : e₁ ∣ u.1 ∧ e₂ ∣ u.2 ∧ liftPair g₁ g₂ u ∈ pairs N := by
      by_contra h; exact hne (if_neg h)
    refine ⟨liftPair g₁ g₂ u, h.2.2, ?_, ?_⟩
    · rw [if_pos ⟨mul_dvd_mul_left g₁ h.1, mul_dvd_mul_left g₂ h.2.1⟩]
      rwa [if_pos h] at hne
    · simp [liftPair, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg₁),
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg₂)]
  · intro x hx hne
    have h : g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 := by by_contra h; exact hne (if_neg h)
    have d1 : e₁ ∣ x.1 / g₁ := Nat.dvd_div_of_mul_dvd h.1
    have d2 : e₂ ∣ x.2 / g₂ := Nat.dvd_div_of_mul_dvd h.2
    have hl : liftPair g₁ g₂ (x.1 / g₁, x.2 / g₂) = x := by
      unfold liftPair
      exact Prod.ext (Nat.mul_div_cancel' ((Dvd.intro e₁ rfl).trans h.1))
        (Nat.mul_div_cancel' ((Dvd.intro e₂ rfl).trans h.2))
    rw [if_pos h, if_pos ⟨d1, d2, by rw [hl]; exact hx⟩, hl]

theorem mOne_liftPair {g₁ g₂ : ℕ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) (u v : ℕ × ℕ) :
    mOne g₁ g₂ (liftPair g₁ g₂ u) (liftPair g₁ g₂ v) = u.1 * v.2 := by
  simp [mOne, liftPair, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg₁),
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg₂)]

theorem mTwo_liftPair {g₁ g₂ : ℕ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) (u v : ℕ × ℕ) :
    mTwo g₁ g₂ (liftPair g₁ g₂ u) (liftPair g₁ g₂ v) = v.1 * u.2 := by
  simp [mTwo, liftPair, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg₁),
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg₂)]

open scoped Classical in
/-- The part of the `H_∞` summand after `α_x \bar α_y`, as a function of `m₁, m₂`. -/
noncomputable def restInf (w : YWeight) (Q T ε : ℝ) (k B J g : ℕ) (m₁ m₂ : ℕ) (t : ℝ) : ℂ :=
  if m₂ < m₁ then
    wHat w T (Real.log m₁ - Real.log m₂) *
      ∑ d ∈ g.divisors, (μ d : ℂ) * hrShift Q ε k g d B J m₁ m₂ t
  else 0

theorem hInfF_eq (w : YWeight) (Q T ε : ℝ) (k B J : ℕ) (α : ℕ × ℕ → ℂ) (g₁ g₂ : ℕ)
    (x y : ℕ × ℕ) (t : ℝ) :
    hInfF w Q T ε k B J α g₁ g₂ x y t = α x * conj (α y) *
      restInf w Q T ε k B J (g₁ * g₂) (mOne g₁ g₂ x y) (mTwo g₁ g₂ x y) t := by
  unfold hInfF restInf
  split_ifs <;> ring

open scoped Classical in
/-- **`H_∞` in reduced coordinates**: for each `(g₁, g₂, e₁, e₂)` the `(x, y)`-sum is the bilinear
form `Σ_{u,v ∈ pairs(N/(g₁g₂))} A_u \bar{A_v} R(u₁v₂, v₁u₂)`. -/
theorem hTot_eq_reduced (w : YWeight) (Q T N ε : ℝ) (k B J : ℕ) (α : ℕ × ℕ → ℂ) (t : ℝ) :
    hTot w Q T N ε k B J α t =
      ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
        (μ e₁ : ℂ) * (μ e₂ : ℂ) * ∑ u ∈ pairs (N / (g₁ * g₂)), ∑ v ∈ pairs (N / (g₁ * g₂)),
          redCoeff N α g₁ g₂ e₁ e₂ u * conj (redCoeff N α g₁ g₂ e₁ e₂ v) *
            restInf w Q T ε k B J (g₁ * g₂) (u.1 * v.2) (v.1 * u.2) t := by
  unfold hTot
  refine sum_congr rfl fun g₁ hg₁ ↦ sum_congr rfl fun g₂ hg₂ ↦ sum_congr rfl fun e₁ _ ↦
    sum_congr rfl fun e₂ _ ↦ ?_
  congr 1
  have hg₁0 : g₁ ≠ 0 := by have := (mem_Icc.1 hg₁).1; omega
  have hg₂0 : g₂ ≠ 0 := by have := (mem_Icc.1 hg₂).1; omega
  -- the inner `y`-sum, for fixed `x`
  have hy : ∀ x ∈ pairs N, (∑ y ∈ pairs N,
      if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then
        hInfF w Q T ε k B J α g₁ g₂ x y t else 0) =
      if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then
        ∑ v ∈ pairs (N / (g₁ * g₂)), (if e₁ ∣ v.1 ∧ e₂ ∣ v.2 ∧ liftPair g₁ g₂ v ∈ pairs N then
          hInfF w Q T ε k B J α g₁ g₂ x (liftPair g₁ g₂ v) t else 0)
      else 0 := by
    intro x _
    split_ifs with hx
    · rw [← sum_pairs_div_eq (e₁ := e₁) (e₂ := e₂) hg₁0 hg₂0
        (fun y ↦ hInfF w Q T ε k B J α g₁ g₂ x y t)]
      refine sum_congr rfl fun y _ ↦ ?_
      by_cases hy' : g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ y.2
      · rw [if_pos ⟨hx.1, hy'.1, hx.2, hy'.2⟩, if_pos hy']
      · rw [if_neg (fun h ↦ hy' ⟨h.2.1, h.2.2.2⟩), if_neg hy']
    · exact sum_eq_zero fun y _ ↦ if_neg fun h ↦ hx ⟨h.1, h.2.2.1⟩
  rw [sum_congr rfl hy, sum_pairs_div_eq (e₁ := e₁) (e₂ := e₂) hg₁0 hg₂0
    (fun x ↦ ∑ v ∈ pairs (N / (g₁ * g₂)), (if e₁ ∣ v.1 ∧ e₂ ∣ v.2 ∧ liftPair g₁ g₂ v ∈ pairs N then
          hInfF w Q T ε k B J α g₁ g₂ x (liftPair g₁ g₂ v) t else 0))]
  refine sum_congr rfl fun u _ ↦ ?_
  unfold redCoeff
  split_ifs with hu
  · refine sum_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · rw [hInfF_eq, mOne_liftPair hg₁0 hg₂0, mTwo_liftPair hg₁0 hg₂0]
    · simp
  · simp

end Young.Hybrid
