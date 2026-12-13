import Mathlib
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset ArithmeticFunction Filter Asymptotics

namespace ThreePrimes

/-- **Vinogradov's three-primes theorem**: every sufficiently large odd number is a sum of
three primes. -/
def ThreePrimesStatement : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, Odd N → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = N

/-- A prime power that is not prime. -/
def ProperPrimePow (n : ℕ) : Prop := IsPrimePow n ∧ ¬ n.Prime

instance : DecidablePred ProperPrimePow := fun n ↦ by unfold ProperPrimePow; infer_instance

end ThreePrimes
