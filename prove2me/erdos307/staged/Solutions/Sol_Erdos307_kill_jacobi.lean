import Mathlib
import Definitions.Def_E307_Basic
import Theorems.Thm_Erdos307_kill_prime

open Erdos307
open Finset
theorem solution {d : ℕ} {α M' : ℤ} (hdvd : (d : ℤ) ∣ α) (hJ : jacobiSym M' d = -1)
    (r : ℤ) : ¬ IsSquare (r * α + M') := by
  obtain ⟨ℓ, hℓ, hℓd, hℓJ⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
  have : Fact ℓ.Prime := ⟨hℓ⟩
  refine kill_prime (ℓ := ℓ) ((Int.natCast_dvd_natCast.2 hℓd).trans hdvd) ?_ r
  rw [← legendreSym.eq_neg_one_iff, jacobiSym.legendreSym.to_jacobiSym]
  exact hℓJ
