/-
Vinogradov's three-primes theorem.
-/
import ThreePrimes.Conditional
import ThreePrimes.PNT

/-!
# Vinogradov's three-primes theorem

Every sufficiently large odd number is a sum of three primes (`threePrimes`).

This combines the circle-method argument of `ThreePrimes.Conditional`, which assumes the prime
number theorem with error term `x / (log x)^A`, with the proof of that theorem in
`ThreePrimes.PNT`.
-/

namespace ThreePrimes

/-- **Vinogradov's three-primes theorem**: every sufficiently large odd number is a sum of
three primes. -/
theorem threePrimes : ThreePrimesStatement :=
  threePrimes_of_PNT pnt

end ThreePrimes
