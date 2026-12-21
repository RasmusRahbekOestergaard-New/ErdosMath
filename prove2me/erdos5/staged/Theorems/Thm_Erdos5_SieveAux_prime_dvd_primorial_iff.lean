import Definitions.Def_Sieve_SelbergBounds_defs
import Definitions.Def_E5_SieveAux

set_option lang.lemmaCmd true
open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
open BoundingSieve SelbergSieve Sieve
open Erdos5
open Erdos5.SieveAux

theorem Erdos5.SieveAux.prime_dvd_primorial_iff (n p : ℕ) (hp : p.Prime) :
    p ∣ primorial n ↔ p ≤ n := by sorry
