/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.MainOm

/-!
# The main-term difference (blueprint, Section 5.5)

`S^{(0)}_{≤Y} − (S^{(0)}_∞ + conj)` is split into its diagonal, the error sum `𝒟`, the sum
`S^{(0)}_{∞,2}` and the far part, each of which is bounded in the earlier files.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid

/-- The pair sum of a gcd-coordinate weight. -/
noncomputable def pairSumR (N : ℝ) (α : ℕ × ℕ → ℂ) (R : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
    R (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
      (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)

/-- Swapping `m₁, m₂` under conjugation conjugates the pair sum. -/
theorem pairSumR_swap (N : ℝ) (α : ℕ × ℕ → ℂ) (R : ℕ → ℕ → ℕ → ℂ) :
    pairSumR N α (fun g m₁ m₂ ↦ conj (R g m₂ m₁)) = conj (pairSumR N α R) := by
  unfold pairSumR
  rw [sum_comm]
  simp only [map_sum]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
  rw [Nat.gcd_comm y.1 x.1, Nat.gcd_comm y.2 x.2]
  have h1 : mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) y x =
      mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y := rfl
  have h2 : mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) y x =
      mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y := rfl
  rw [h1, h2]
  simp only [map_mul, Complex.conj_conj]
  ring

theorem pairSumR_add (N : ℝ) (α : ℕ × ℕ → ℂ) (R R' : ℕ → ℕ → ℕ → ℂ) :
    pairSumR N α (fun g m₁ m₂ ↦ R g m₁ m₂ + R' g m₁ m₂) = pairSumR N α R + pairSumR N α R' := by
  unfold pairSumR
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  ring

open scoped Classical in
/-- **The main-term difference, split.** -/
theorem norm_main_diff_le (w : YWeight) {N Q T Y : ℝ} {k B J : ℕ} (J₀ : ℕ → ℕ) (α : ℕ × ℕ → ℂ)
    (hα : ∀ x, ¬ Nat.Coprime (x.1 * x.2) k → α x = 0) (hk : k ≠ 0) (hY : Y ≤ 2 * Q)
    (hB : ⌊2 * Q⌋₊ ≤ B) (hNB : ⌊N⌋₊ * ⌊N⌋₊ ≤ B) :
    let Minf := ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y <
              mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y then
            α x * conj (α y) * wHat w T (logRatio x y) * aInf Q k B J x y
          else 0
    ‖(∑ u ∈ pairs N, ∑ v ∈ pairs N, α u * conj (α v) * wHat w T (logRatio u v) *
          aSmall Q Y k u v) - (Minf + conj Minf)‖ ≤
      ‖∑ x ∈ pairs N, α x * conj (α x) * wHat w T (logRatio x x) * aSmall Q Y k x x‖ +
        ‖∑ x ∈ pairs N, α x * conj (α x) *
          RD w T Y k B (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
            (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
            (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)‖ +
        ‖pairSumR N α (RD w T Y k B)‖ + 2 * ‖pairSumR N α (ROm w Q T Y k B J₀)‖ +
        2 * ‖pairSumR N α (Rfar w Q T Y k B J J₀)‖ := by
  intro Minf
  rw [main_diff_sum_eq w Q T N Y k B J α, offD_add_conj_eq w J₀ α hα hk hY hB hNB]
  have hsym : (∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
        (RD w T Y k B (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) +
          Rsym w Q T Y k B J J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y))) =
      pairSumR N α (RD w T Y k B) +
        ((pairSumR N α (ROm w Q T Y k B J₀) + pairSumR N α (Rfar w Q T Y k B J J₀)) +
          conj (pairSumR N α (ROm w Q T Y k B J₀) + pairSumR N α (Rfar w Q T Y k B J J₀))) := by
    rw [← pairSumR_add, ← pairSumR_swap, ← pairSumR_add, ← pairSumR_add]
    unfold pairSumR Rsym
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    simp only [map_add]
  rw [hsym]
  set a := ∑ x ∈ pairs N, α x * conj (α x) * wHat w T (logRatio x x) * aSmall Q Y k x x
  set b := ∑ x ∈ pairs N, α x * conj (α x) *
          RD w T Y k B (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
            (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
            (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
  set D := pairSumR N α (RD w T Y k B)
  set O := pairSumR N α (ROm w Q T Y k B J₀)
  set F := pairSumR N α (Rfar w Q T Y k B J J₀)
  have h1 : ‖a + (D + ((O + F) + conj (O + F)) - b)‖ ≤ ‖a‖ + ‖b‖ + ‖D‖ + 2 * ‖O‖ + 2 * ‖F‖ := by
    have e1 := norm_add_le a (D + ((O + F) + conj (O + F)) - b)
    have e2 := norm_sub_le (D + ((O + F) + conj (O + F))) b
    have e3 := norm_add_le D ((O + F) + conj (O + F))
    have e4 := norm_add_le (O + F) (conj (O + F))
    have e5 := norm_add_le O F
    rw [RCLike.norm_conj] at e4
    linarith
  exact h1

end Young.Hybrid
