import Mathlib
import Definitions.Def_EH_LargeSieveCharacters

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.largeSieve_farey {Q : ℕ} (hQ : 1 ≤ Q) (M : ℝ) (N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, ∑ b ∈ range q with Nat.Coprime b q,
        ‖∑ n ∈ range N, a n * eC ((M + n) * (-(b : ℝ) / q))‖ ^ 2 ≤
      (4 * N + 5 * (Q : ℝ) ^ 2 + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by sorry
