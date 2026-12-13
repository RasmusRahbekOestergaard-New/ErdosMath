import Mathlib
import Definitions.Def_TP_ThreePrimes_PsiBounds
import Theorems.Thm_ThreePrimes_norm_S_sub_major_le
import Theorems.Thm_ThreePrimes_exists_psiMod_uniform

open Finset ArithmeticFunction ElliottHalberstam Filter Asymptotics
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution (hPNT : PNTStatement) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : ℕ, 1 ≤ q → ∀ a : ℤ, IsCoprime a q → ∀ β : ℝ,
      ‖S N (a / q + β) - (((μ q : ℤ) : ℂ) / q.totient) * T N β‖ ≤
        q.totient * (C * N / Real.log N ^ A * (1 + 2 * Real.pi * |β| * N)) +
          q * Real.log N := by
  obtain ⟨C, hC, N₀, h⟩ := exists_psiMod_uniform hPNT hA
  refine ⟨C, hC, N₀, fun N hN q hq a ha β ↦ ?_⟩
  exact norm_S_sub_major_le (by omega) ha N β (fun b hb m hm ↦
    h N hN q hq b (mem_filter.1 hb).2 m hm)
