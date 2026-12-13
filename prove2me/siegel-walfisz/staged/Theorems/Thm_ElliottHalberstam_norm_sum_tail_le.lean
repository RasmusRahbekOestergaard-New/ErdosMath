import Mathlib
import Definitions.Def_EH_DirichletSeriesBounds

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.norm_sum_tail_le (f : ZMod q → ℂ) (h0 : ∑ i, f i = 0) (h1 : ∀ i, ‖f i‖ ≤ 1) (j : ℕ)
    {s : ℂ} (hs : 1 ≤ s.re) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x : ℝ, 1 ≤ x → (2 + Real.log x) ^ j ≤ K * √x) {N M : ℕ} (hN : 1 ≤ N)
    (hNM : N + 1 ≤ M) :
    ‖∑ n ∈ Ico (N + 1) M, f (n : ZMod q) * logPowCpow j s n‖
      ≤ q * (3 * (j + ‖s‖) * K / √(N : ℝ)) := by sorry
