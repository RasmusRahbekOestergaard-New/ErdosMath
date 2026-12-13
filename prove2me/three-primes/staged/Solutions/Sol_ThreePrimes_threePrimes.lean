import Mathlib
import Definitions.Def_TP_ThreePrimes_Assembly
import Definitions.Def_TP_ThreePrimes_Reduction
import Definitions.Def_TP_ThreePrimes_PNT
import Theorems.Thm_ThreePrimes_threePrimes_of_R_lower
import Theorems.Thm_ThreePrimes_R_lower_of_PNT
import Theorems.Thm_ThreePrimes_pnt

section
open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical

namespace ThreePrimes

end ThreePrimes

namespace ThreePrimes

end ThreePrimes

namespace ThreePrimes

/-- **Vinogradov's three-primes theorem**, assuming the prime number theorem with a
log-power error term: every sufficiently large odd number is a sum of three primes. -/
theorem threePrimes_of_PNT (hPNT : PNTStatement) : ThreePrimesStatement :=
  threePrimes_of_R_lower (R_lower_of_PNT hPNT)

end ThreePrimes
end

open ThreePrimes
theorem solution : ThreePrimesStatement :=
  threePrimes_of_PNT pnt
