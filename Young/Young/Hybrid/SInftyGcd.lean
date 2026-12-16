/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SInftyTrunc

/-!
# Fixing the gcds by Möbius inversion (blueprint, Prop. 5.5, Step 2)

For pairs `x = (a₁, b₁)`, `y = (a₂, b₂)`, the cross terms are `m₁ = a₁b₂/(g₁g₂)`,
`m₂ = a₂b₁/(g₁g₂)` with `g₁ = (a₁, a₂)`, `g₂ = (b₁, b₂)` (`gcd_mul_cross`). The gcds couple
`x` and `y`. Instead of the paper's parametrisation by smooth parts, fix them by Möbius:
`1[(a₁, a₂) = g₁] = Σ_e μ(e) 1[g₁e ∣ a₁] 1[g₁e ∣ a₂]`, which is separable.

* `sum_moebius_gcd_eq`: `Σ_{g, e ≤ B} μ(e) 1[ge ∣ n] H(g) = H(n)` for `1 ≤ n ≤ B`.
* `sum_pairs_gcd_eq`: `Σ_{x,y} F((a₁,a₂), (b₁,b₂), x, y)` equals
  `Σ_{g₁,g₂,e₁,e₂} μ(e₁)μ(e₂) Σ_{x,y} 1[g₁e₁ ∣ a₁, a₂; g₂e₂ ∣ b₁, b₂] F(g₁, g₂, x, y)`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Young.Hybrid

open scoped Classical in
/-- **Möbius fixes a gcd**: `Σ_{g, e ≤ B} μ(e) 1[ge ∣ n] H(g) = H(n)` for `1 ≤ n ≤ B`. -/
theorem sum_moebius_gcd_eq {n B : ℕ} (hn : n ≠ 0) (hnB : n ≤ B) (H : ℕ → ℂ) :
    ∑ g ∈ Icc 1 B, ∑ e ∈ Icc 1 B, (μ e : ℂ) * (if g * e ∣ n then H g else 0) = H n := by
  have hg : ∀ g ∈ Icc 1 B, ∑ e ∈ Icc 1 B, (μ e : ℂ) * (if g * e ∣ n then H g else 0) =
      if g = n then H g else 0 := by
    intro g hgB
    have hg1 : 1 ≤ g := (mem_Icc.1 hgB).1
    by_cases hgn : g ∣ n
    · have e1 : ∑ e ∈ Icc 1 B, (μ e : ℂ) * (if g * e ∣ n then H g else 0) =
          H g * ∑ e ∈ (n / g).divisors, (μ e : ℂ) := by
        rw [mul_sum, ← sum_filter_add_sum_filter_not (Icc 1 B) (fun e ↦ g * e ∣ n)]
        rw [sum_eq_zero (s := (Icc 1 B).filter fun e ↦ ¬ g * e ∣ n)
          fun e he ↦ by rw [if_neg (mem_filter.1 he).2, mul_zero], add_zero]
        rw [sum_congr rfl fun e he ↦ by rw [if_pos (mem_filter.1 he).2, mul_comm]]
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext e
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        have hq : n / g ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hgn) hg1).ne'
        constructor
        · rintro ⟨-, h⟩
          exact ⟨(Nat.dvd_div_iff_mul_dvd hgn).2 h, hq⟩
        · rintro ⟨h, -⟩
          have h' := (Nat.dvd_div_iff_mul_dvd hgn).1 h
          have he0 : e ≠ 0 := by rintro rfl; exact hq (Nat.eq_zero_of_zero_dvd h)
          refine ⟨⟨Nat.one_le_iff_ne_zero.2 he0, ?_⟩, h'⟩
          exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) h).trans ((Nat.div_le_self _ _).trans hnB)
      rw [e1, sum_moebius_divisors_eq]
      by_cases h1 : g = n
      · subst h1; simp [Nat.div_self (Nat.pos_of_ne_zero hn)]
      · rw [if_neg h1, if_neg, mul_zero]
        intro h2
        exact h1 (by
          have := Nat.div_mul_cancel hgn
          rw [h2, one_mul] at this
          exact this)
    · rw [if_neg (show ¬ g = n from fun h ↦ hgn (h ▸ dvd_rfl))]
      exact sum_eq_zero fun e _ ↦ by
        rw [if_neg (fun h ↦ hgn (dvd_trans (dvd_mul_right g e) h)), mul_zero]
  rw [sum_congr rfl hg, sum_ite_eq' (Icc 1 B) n H]
  rw [if_pos (mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hn, hnB⟩)]

theorem gcd_le_floor {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    Nat.gcd x.1 y.1 ≤ ⌊N⌋₊ ∧ Nat.gcd x.2 y.2 ≤ ⌊N⌋₊ ∧ Nat.gcd x.1 y.1 ≠ 0 ∧
      Nat.gcd x.2 y.2 ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := mem_pairs hx
  have hb1 : x.1 ≤ ⌊N⌋₊ := Nat.le_floor (by
    have : (x.1 : ℝ) ≤ x.1 * x.2 := by
      have : (1 : ℝ) ≤ x.2 := by exact_mod_cast h2
      nlinarith [show (0 : ℝ) ≤ x.1 from Nat.cast_nonneg _]
    linarith)
  have hb2 : x.2 ≤ ⌊N⌋₊ := Nat.le_floor (by
    have : (x.2 : ℝ) ≤ x.1 * x.2 := by
      have : (1 : ℝ) ≤ x.1 := by exact_mod_cast h1
      nlinarith [show (0 : ℝ) ≤ x.2 from Nat.cast_nonneg _]
    linarith)
  refine ⟨(Nat.gcd_le_left _ (by omega)).trans hb1, (Nat.gcd_le_left _ (by omega)).trans hb2,
    ?_, ?_⟩
  · exact (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
  · exact (Nat.gcd_pos_of_pos_left _ (by omega)).ne'

open scoped Classical in
/-- **The gcds fixed by Möbius**: with `B = ⌊N⌋`, `Σ_{x,y} F((a₁,a₂), (b₁,b₂), x, y)` equals
`Σ_{g₁,g₂,e₁,e₂ ≤ B} μ(e₁)μ(e₂) Σ_{x,y} 1[g₁e₁ ∣ a₁, a₂] 1[g₂e₂ ∣ b₁, b₂] F(g₁, g₂, x, y)`. -/
theorem sum_pairs_gcd_eq (N : ℝ) (F : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → ℂ) :
    ∑ x ∈ pairs N, ∑ y ∈ pairs N, F (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y =
      ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
        (μ e₁ : ℂ) * (μ e₂ : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then F g₁ g₂ x y
          else 0 := by
  set B := ⌊N⌋₊
  have hpt : ∀ x ∈ pairs N, ∀ y ∈ pairs N, F (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y =
      ∑ g₁ ∈ Icc 1 B, ∑ g₂ ∈ Icc 1 B, ∑ e₁ ∈ Icc 1 B, ∑ e₂ ∈ Icc 1 B,
        (μ e₁ : ℂ) * (μ e₂ : ℂ) *
          if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then F g₁ g₂ x y
          else 0 := by
    intro x hx y hy
    obtain ⟨h1, h2, h3, h4⟩ := gcd_le_floor hx hy
    rw [← sum_moebius_gcd_eq h3 h1 fun g₁ ↦ F g₁ (Nat.gcd x.2 y.2) x y]
    refine sum_congr rfl fun g₁ _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun e₁ _ ↦ ?_
    rw [← sum_moebius_gcd_eq h4 h2 fun g₂ ↦
      (μ e₁ : ℂ) * (if g₁ * e₁ ∣ Nat.gcd x.1 y.1 then F g₁ g₂ x y else 0)]
    refine sum_congr rfl fun g₂ _ ↦ sum_congr rfl fun e₂ _ ↦ ?_
    simp only [Nat.dvd_gcd_iff]
    split_ifs <;> simp_all <;> ring
  rw [sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ hpt x hx y hy, ← sum_product']
  rw [sum_comm (s := pairs N ×ˢ pairs N)]
  refine sum_congr rfl fun g₁ _ ↦ ?_
  rw [sum_comm (s := pairs N ×ˢ pairs N)]
  refine sum_congr rfl fun g₂ _ ↦ ?_
  rw [sum_comm (s := pairs N ×ˢ pairs N)]
  refine sum_congr rfl fun e₁ _ ↦ ?_
  rw [sum_comm (s := pairs N ×ˢ pairs N)]
  refine sum_congr rfl fun e₂ _ ↦ ?_
  rw [← sum_product' (s := pairs N) (t := pairs N), mul_sum]

end Young.Hybrid
