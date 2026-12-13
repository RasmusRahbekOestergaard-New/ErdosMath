import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_ThetaForm

open Finset Real ArithmeticFunction

theorem ElliottHalberstam.psiMod_sub_thetaMod (x : ℝ) (q : ℕ) (a : ZMod q) :
    psiMod x q a - thetaMod x q a = ∑ n ∈ properPowers ⌊x⌋₊ q a, Λ n := by sorry
