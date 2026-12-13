import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds
import Definitions.Def_EH_SiegelWalfisz
import Theorems.Thm_ElliottHalberstam_siegelWalfisz_of_char
import Theorems.Thm_ElliottHalberstam_siegelWalfiszChar_of_siegel
import Theorems.Thm_ElliottHalberstam_siegel

section
open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- **Siegel's theorem implies the Siegel–Walfisz theorem.** -/
theorem siegelWalfisz_of_siegel (hS : SiegelStatement) : SiegelWalfiszStatement :=
  siegelWalfisz_of_char (siegelWalfiszChar_of_siegel hS)

end ElliottHalberstam
end

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
open ElliottHalberstam in
theorem solution : SiegelWalfiszStatement := siegelWalfisz_of_siegel siegel
