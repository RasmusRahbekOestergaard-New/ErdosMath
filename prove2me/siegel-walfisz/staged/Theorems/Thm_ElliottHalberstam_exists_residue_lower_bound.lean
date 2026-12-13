import Mathlib
import Definitions.Def_EH_SiegelApplication

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam

theorem ElliottHalberstam.exists_residue_lower_bound :
    ∃ C > (0 : ℝ), ∀ (a : ArithmeticFunction ℂ), (∀ n, 0 ≤ a n) → a 1 = 1 →
      (∀ s : ℂ, 1 < s.re → LSeriesSummable ↗a s) →
      ∀ (P : ℂ → ℂ), Differentiable ℂ P →
      (∀ s : ℂ, 1 < s.re → LSeries ↗a s = riemannZeta s * P s) →
      ∀ (lam B0 : ℝ), 0 ≤ lam → P 1 = lam → 1 ≤ B0 → lam ≤ B0 →
      (∀ s ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖P s‖ ≤ B0) →
      ∀ β : ℝ, 7 / 8 ≤ β → β < 1 → (riemannZeta β * P β).re ≤ 0 →
      1 - β ≤ C * B0 ^ (8 * (1 - β)) * lam := by sorry
