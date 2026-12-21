import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_SieveAux
import Definitions.Def_E5_Rho

open Finset
open scoped ArithmeticFunction.omega

namespace Erdos5

/-- The density function `ν(m) = ρ_d(m) / m`. -/
noncomputable def nu (d : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun m => if m = 0 then 0 else rho d m / m, by simp⟩

theorem nu_apply (d : ℕ) {m : ℕ} (hm : m ≠ 0) : nu d m = rho d m / m := by
  simp [nu, hm]

theorem nu_completelyMultiplicative (d : ℕ) : Sieve.CompletelyMultiplicative (nu d) := by
  refine ⟨by simp [nu, rho_one], fun a b => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp [nu]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [nu]
  rw [nu_apply d (mul_ne_zero ha hb), nu_apply d ha, nu_apply d hb, rho_mul d ha hb]
  push_cast
  rw [div_mul_div_comm]

theorem nu_prime (d : ℕ) {p : ℕ} (hp : p.Prime) :
    nu d p = (if p ∣ d then 1 else 2) / p := by
  rw [nu_apply d hp.ne_zero, rho_prime d hp]

/-- The sieve problem: sift the numbers `n (n + d)`, `n < x`, by the primes `≤ Y`. -/
noncomputable def twinSieve (d x Y : ℕ) (hd : Even d) (hY : 1 ≤ Y) : SelbergSieve where
  support := (range x).image fun n => n * (n + d)
  prodPrimes := primorial Y
  prodPrimes_squarefree := Sieve.primorial_squarefree Y
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := x
  nu := nu d
  nu_mult := Erdos5.SieveAux.CompletelyMultiplicative.isMultiplicative (nu_completelyMultiplicative d)
  nu_pos_of_prime := fun p hp _ => by
    rw [nu_prime d hp]
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    split_ifs <;> positivity
  nu_lt_one_of_prime := fun p hp _ => by
    rw [nu_prime d hp]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [div_lt_one hp0]
    split_ifs with h
    · exact_mod_cast hp.one_lt
    · have hp2 : p ≠ 2 := fun h2 => h (h2 ▸ hd.two_dvd)
      have : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      exact_mod_cast this
  level := Y
  one_le_level := by exact_mod_cast hY

variable (d x Y : ℕ) (hd : Even d) (hY : 1 ≤ Y)

end Erdos5
