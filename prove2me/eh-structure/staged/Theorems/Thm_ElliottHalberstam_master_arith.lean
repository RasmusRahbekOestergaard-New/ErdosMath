import Mathlib
import Definitions.Def_EH_LargeModuli
import Definitions.Def_EH_Conductor
import Definitions.Def_EH_SiegelWalfisz
import Definitions.Def_EH_PartialSummation

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.master_arith {L a b p r s x w c Sφ small JQ JN lN lN1 ψV Q Q₁ U N sU sN : ℝ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (hr : 0 < r) (hs : 0 ≤ s) (hx : 0 ≤ x)
    (hw : 0 ≤ w) (_ : 0 ≤ c)
    (_ : 0 ≤ Sφ) (hSφ : Sφ ≤ 8 * L ^ 2) (hsmall0 : 0 ≤ small)
    (hsmall : small ≤ Q₁ ^ 2 * w)
    (hJQ0 : 0 ≤ JQ) (hJQ : JQ ≤ 3 * L) (hJN0 : 0 ≤ JN) (hJN : JN ≤ 3 * L)
    (hlN0 : 0 ≤ lN) (hlN : lN ≤ L) (hlN10 : 0 ≤ lN1) (hlN1 : lN1 ≤ 5 * L)
    (hψ0 : 0 ≤ ψV) (hψ : ψV ≤ 4 * b * L)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ a) (hQ₁p : p ≤ Q₁) (hQ₁ : Q₁ ≤ c * p)
    (hU0 : 0 ≤ U) (hU : U ≤ 2 * b) (hN0 : 0 ≤ N) (hN : N ≤ x)
    (hsU : r ≤ sU) (hsN0 : 0 ≤ sN) (hsN : sN ≤ s) :
    Sφ * (small + JQ * (4 * Q * ψV + 8 * Q ^ 2 * (U * (lN + ψV)) +
        JN * (lN1 * (lN * (14 * N / Q₁ + 18 * N / sU + 16 * N / sU + 20 * Q * sN))))) +
      Q ^ 2 * lN ≤
    8 * c ^ 2 * (L ^ 2 * p ^ 2 * w) + 384 * (L ^ 4 * (a * b)) + 384 * (L ^ 4 * (a ^ 2 * b)) +
      1536 * (L ^ 4 * (a ^ 2 * b ^ 2)) + 5040 * (L ^ 6 * (x / p)) + 12240 * (L ^ 6 * (x / r)) +
      7200 * (L ^ 6 * (a * s)) + L ^ 1 * a ^ 2 := by sorry
