import Mathlib
import Definitions.Def_EH_ThetaFormMore
import Definitions.Def_EH_SiegelTheorem

open Finset Real

namespace PrimeGapsChallenge

noncomputable def Real.primeCountingZMod (x : ℝ) (q : ℕ) (a : ZMod q) : ℕ :=
  {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ≤ x}.ncard

-- from PNT+
noncomputable def pi (x : ℝ) : ℝ :=
  ⌊x⌋₊.primeCounting

local notation "π(" x "; " q ", " a ")" => Real.primeCountingZMod x q a
local notation "π(" x ")" => pi x

open Nat in
-- Corresponds to (1.3) in James Maynard's paper *Small gaps between primes*.
def BombieriVinogradov : Prop := ∀ θ < (1 / 2 : ℝ), ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
    ∑ q ∈ Icc (1 : ℕ) ⌊x ^ θ⌋₊, ⨆ a : (ZMod q)ˣ, |(π(x; q, a) - π(x) / φ q : ℝ)| ≤ c * x / x.log ^ A

end PrimeGapsChallenge

namespace ElliottHalberstam

end ElliottHalberstam
