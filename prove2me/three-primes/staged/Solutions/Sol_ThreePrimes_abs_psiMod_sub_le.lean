import Mathlib
import Definitions.Def_TP_ThreePrimes_PsiBounds
import Theorems.Thm_ElliottHalberstam_siegelWalfisz

open Finset ArithmeticFunction ElliottHalberstam Filter Asymptotics
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution (hPNT : PNTStatement) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ q : ℕ, 1 ≤ q → ∀ b : ℕ, Nat.Coprime b q →
      |psiMod x q b - x / q.totient| ≤ C * x / Real.log x ^ A := by
  obtain ⟨C₁, hC₁, h₁⟩ := siegelWalfisz A hA
  obtain ⟨C₂, hC₂, h₂⟩ := hPNT A hA
  refine ⟨C₁ + C₂, by positivity, fun x hx q hq b hb ↦ ?_⟩
  have : NeZero q := ⟨by omega⟩
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  set u : (ZMod q)ˣ := ZMod.unitOfCoprime b hb
  have hu : ((u : ZMod q)) = (b : ZMod q) := ZMod.coe_unitOfCoprime b hb
  have hE : |psiMod x q b - Chebyshev.psi x / q.totient| ≤ EPsi x q := by
    rw [← hu]
    exact le_ciSup (f := fun a : (ZMod q)ˣ ↦ |psiMod x q a - Chebyshev.psi x / q.totient|)
      (Set.finite_range _).bddAbove u
  have h1 := (hE.trans (h₁ x hx q hq))
  have h2 : |Chebyshev.psi x / q.totient - x / q.totient| ≤ C₂ * x / Real.log x ^ A := by
    rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < q.totient)]
    exact (div_le_self (abs_nonneg _) hφ).trans (h₂ x hx)
  calc |psiMod x q b - x / q.totient|
      ≤ |psiMod x q b - Chebyshev.psi x / q.totient| +
          |Chebyshev.psi x / q.totient - x / q.totient| := abs_sub_le _ _ _
    _ ≤ C₁ * x / Real.log x ^ A + C₂ * x / Real.log x ^ A := add_le_add h1 h2
    _ = (C₁ + C₂) * x / Real.log x ^ A := by ring
