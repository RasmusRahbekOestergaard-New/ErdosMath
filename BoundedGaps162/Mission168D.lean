import Mathlib

/-!
# Draft mission statements, layer D (distribution of primes): the first, fully precise part

From Song–Yue, *Bounded Gaps Between Primes: An Upper Bound of 168*, ePrint 2026/3342,
Definitions 2.5–2.7 and Lemmas 2.8 and 2.22. Statements only.
-/

namespace Gaps168

open Finset Real
open scoped Classical

/-- Definition 2.5: `Q` is `r`-fold `Y`-densely divisible. Order zero imposes nothing; at order
`r + 1`, for all `j + k = r` and `1 ≤ t ≤ Y Q` there is a factorization `Q = a b` with
`t / Y ≤ b ≤ t`, `a` of order `j` and `b` of order `k`. -/
def DenselyDivisible : ℕ → ℝ → ℕ → Prop
  | 0, _, _ => True
  | r + 1, Y, Q => ∀ j k : ℕ, j + k = r → ∀ t : ℝ, 1 ≤ t → t ≤ Y * Q →
      ∃ a b : ℕ, Q = a * b ∧ t / Y ≤ b ∧ (b : ℝ) ≤ t ∧
        DenselyDivisible j Y a ∧ DenselyDivisible k Y b
termination_by r => r
decreasing_by all_goals omega

/-- Definition 2.7: the primes of `J` that are `≡ a (mod q)`, minus `1/φ(q)` times the primes
of `J` coprime to `q`. -/
noncomputable def primeDiscrepancy (J : Finset ℕ) (q a : ℕ) : ℝ :=
  ((J.filter fun n => n.Prime ∧ n ≡ a [MOD q]).card : ℝ) -
    ((J.filter fun n => n.Prime ∧ n.Coprime q).card : ℝ) / (q.totient : ℝ)

/-- Definition 2.7: the parameter ranges for orders `r = 1, 2, 3`. -/
def LevelParams : ℕ → ℝ → ℝ → Prop
  | 1, ω, δ => 108 * ω + 30 * δ < 1
  | 2, ω, δ => 280 * ω + 80 * δ < 3
  | 3, ω, δ => 240 * ω + 80 * δ < 3
  | _, _, _ => False

/-- Lemma 2.8, first half: Bombieri–Vinogradov for prime counts in subintervals of `[x, 2x)`. -/
def BVSubintervals : Prop :=
  ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ m M : ℕ, x ≤ m → m ≤ M → (M : ℝ) ≤ 2 * x →
    ∑ q ∈ Icc 1 ⌊x ^ (1 / 2 - ε)⌋₊,
        (⨆ a ∈ (range q).filter (fun a => a.Coprime q), |primeDiscrepancy (Ico m M) q a|) ≤
      C * x / Real.log x ^ A

/-- Lemma 2.8, second half: level `x^(1/2 + 2ω)` on `r`-fold `x^δ`-densely divisible divisors
of any squarefree `P`, for one class `a` coprime to `P`, uniformly in `P`, `a` and the subinterval. -/
def DenselyDivisibleLevel (r : ℕ) (ω δ : ℝ) : Prop :=
  ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ P : ℕ, Squarefree P → ∀ a : ℕ,
    a.Coprime P → ∀ m M : ℕ, x ≤ m → m ≤ M → (M : ℝ) ≤ 2 * x →
      ∑ q ∈ P.divisors.filter
          (fun q => DenselyDivisible r (x ^ δ) q ∧ (q : ℝ) ≤ x ^ (1 / 2 + 2 * ω - ε)),
        |primeDiscrepancy (Ico m M) q a| ≤ C * x / Real.log x ^ A

theorem bv_subintervals : BVSubintervals := by
  sorry

/-- Lemma 2.8 (Zhang, Polymath8a, as cited from OpenAI's preprint). -/
theorem densely_divisible_level (r : ℕ) (ω δ : ℝ) (hω : 0 < ω) (hδ : 0 < δ)
    (h : LevelParams r ω δ) : DenselyDivisibleLevel r ω δ := by
  sorry

/-- Lemma 2.22: complete sums with phase `(r u + s a u⁻¹)/q` over units, by Weil's bound. -/
theorem weil_inverse_sums : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (a r s : ℤ), 0 < q → Squarefree q →
    IsCoprime a q →
      ‖∑ u ∈ (range q).filter (fun u => u.Coprime q), Complex.exp (2 * π * Complex.I *
          (((r * (u : ZMod q) + s * a * (u : ZMod q)⁻¹).val : ℝ) / q))‖ ≤
        C * (q.divisors.card : ℝ) ^ C * Real.sqrt q * (Nat.gcd (Int.gcd r s) q : ℝ) := by
  sorry

end Gaps168
