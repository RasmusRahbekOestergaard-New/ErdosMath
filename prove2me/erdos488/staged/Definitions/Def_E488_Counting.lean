import Mathlib
import Definitions.Def_E488_Smooth

open Finset

open scoped Classical

namespace Erdos488

/-- The product of the 18 primes below 62. -/
def Pr : ℕ := ∏ p ∈ Nat.primesBelow 62, p

/-- `W = ∏_{p ≤ 61} (1 - 1/p)`. -/
noncomputable def W : ℝ := ∏ p ∈ Nat.primesBelow 62, (1 - 1 / (p : ℝ))

/-- `Su u c = {u·j : 1 ≤ j ≤ P·c, gcd(j, P) = 1}`: the integers up to `u·P·c` whose 61-smooth
part is exactly `u`. -/
noncomputable def Su (u c : ℕ) : Finset ℕ := ({j ∈ Ico 1 (1 + Pr * c) | Pr.Coprime j}).image (u * ·)

section window

variable (T : ℕ)

/-- The set `A`: smooth numbers in `(T, 67T - 1]`. -/
noncomputable def Aset : Finset ℕ := {u ∈ Ioc T (67 * T - 1) | u ∈ S}

/-- The multiples set `B` exactly as in the statement of the problem. -/
def Bset (A : Finset ℕ) : Set ℕ := {n ≥ 1 | ∃ a ∈ A, a ∣ n}

/-- The modulus `m = (n + 1)·P·∏_{u ∈ U} u`. -/
def mval (U : Finset ℕ) : ℕ := (67 * T - 1 + 1) * Pr * ∏ u ∈ U, u

end window

end Erdos488
