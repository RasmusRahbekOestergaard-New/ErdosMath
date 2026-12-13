import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_LFunctionLowerBounds
import Definitions.Def_EH_SiegelWalfiszReduction
import Theorems.Thm_ElliottHalberstam_bombieriVinogradov_of_siegelWalfisz
import Theorems.Thm_ElliottHalberstam_siegelWalfisz_of_char
import Theorems.Thm_ElliottHalberstam_siegelWalfiszChar_of_siegel
import Theorems.Thm_ElliottHalberstam_siegel

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

/-- Bombieri–Vinogradov (ψ form) from the Siegel–Walfisz bound for character sums. -/
theorem bombieriVinogradov_of_char (h : SiegelWalfiszCharStatement) :
    BombieriVinogradovStatementPsi :=
  bombieriVinogradov_of_siegelWalfisz (siegelWalfisz_of_char h)

end ElliottHalberstam
end

section
open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- **Siegel's theorem implies the Bombieri–Vinogradov theorem** (ψ form). -/
theorem bombieriVinogradov_of_siegel (hS : SiegelStatement) : BombieriVinogradovStatementPsi :=
  bombieriVinogradov_of_char (siegelWalfiszChar_of_siegel hS)

end ElliottHalberstam
end

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
open ElliottHalberstam in
theorem solution : BombieriVinogradovStatementPsi :=
  bombieriVinogradov_of_siegel siegel
