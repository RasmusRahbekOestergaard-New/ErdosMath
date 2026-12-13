import Mathlib
import Definitions.Def_EH_ThetaForm

open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- The indicator combination whose partial sums are `π(N; q, a) − π(N)/φ(q)`. -/
noncomputable def fErr (q : ℕ) (a : ZMod q) (m : ℕ) : ℝ :=
  (if ((m : ℕ) : ZMod q) = a ∧ m.Prime then 1 else 0) -
    (if m.Prime then 1 else 0) / (q.totient : ℝ)

end ElliottHalberstam
