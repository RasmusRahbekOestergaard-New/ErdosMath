import Mathlib
import Definitions.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.transfer {E₁ E₂ : ℕ → ℕ → ℝ} {α w : ℕ → ℝ} {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ')
    (hθ'1 : θ' ≤ 1) (h1nn : ∀ n q, 0 ≤ E₁ n q)
    (hα : ∀ N, 2 ≤ N → 0 ≤ α N) (hw : ∀ n, 2 ≤ n → 0 ≤ w n)
    (htot : ∀ N, 2 ≤ N → α N + ∑ n ∈ Ico 2 N, w n ≤ 2 * (2 + Real.log N))
    (hAbel : ∀ N q, 2 ≤ N → 1 ≤ q → E₂ N q ≤ α N * E₁ N q + ∑ n ∈ Ico 2 N, w n * E₁ n q)
    (htriv : ∀ n N Q : ℕ, 2 ≤ n → n ≤ N → Q ≤ N + 1 →
      ∑ q ∈ Icc 1 Q, E₁ n q ≤ 5 * (2 + Real.log N) ^ 3 * (n + Q))
    (hsrc : ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ n : ℕ, 2 < n →
      ∑ q ∈ Icc 1 ⌊(n : ℝ) ^ θ'⌋₊, E₁ n q ≤ C * n / Real.log n ^ A)
    {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ N Q : ℕ, 2 ≤ N → (Q : ℝ) ≤ ((N : ℝ) + 1) ^ θ →
      ∑ q ∈ Icc 1 Q, E₂ N q ≤ C * N / Real.log N ^ A := by sorry
