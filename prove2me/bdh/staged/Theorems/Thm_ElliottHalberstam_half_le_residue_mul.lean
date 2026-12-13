import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds

open Finset LSeries Filter Topology Nat
open ElliottHalberstam

theorem ElliottHalberstam.half_le_residue_mul {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (ha1 : 1 ≤ a 1)
    (habs : abscissaOfAbsConv (fun n ↦ (a n : ℂ)) ≤ 1)
    {H : ℂ → ℂ} (hH : Differentiable ℂ H) {lam : ℝ} (hlam : 0 ≤ lam)
    (hFH : ∀ s : ℂ, 1 < s.re → LSeries (fun n ↦ (a n : ℂ)) s = H s + lam / (s - 1))
    {B : ℝ} (hB : ∀ s ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖H s‖ ≤ B)
    {β : ℝ} (hβ : 7 / 8 ≤ β) (hβ1 : β < 1) (hneg : (H β).re ≤ lam / (1 - β))
    {M : ℕ} (hM : 1 ≤ M) (hBM : 4 * B * (3 / 4 : ℝ) ^ M ≤ 1 / 2) :
    1 / 2 ≤ lam * (1 / (1 - β) + M * (2 - β) ^ M) := by sorry
