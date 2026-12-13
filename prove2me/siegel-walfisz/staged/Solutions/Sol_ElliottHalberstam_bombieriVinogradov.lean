import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_LFunctionLowerBounds
import Definitions.Def_EH_SiegelWalfisz
import Definitions.Def_EH_SiegelWalfiszReduction
import Theorems.Thm_ElliottHalberstam_bombieriVinogradovStatement_iff_psi
import Theorems.Thm_ElliottHalberstam_bombieriVinogradov_of_siegelWalfisz
import Theorems.Thm_ElliottHalberstam_siegelWalfisz_of_char
import Theorems.Thm_ElliottHalberstam_siegelWalfiszChar_of_siegel
import Theorems.Thm_ElliottHalberstam_siegel

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- The conjecture contains the Bombieri–Vinogradov range. -/
theorem ElliottHalberstamConjecture.bombieriVinogradov (h : ElliottHalberstamConjecture) :
    BombieriVinogradovStatement :=
  fun θ hθ ↦ h θ (by linarith)

theorem ElliottHalberstamConjecturePsi.bombieriVinogradov (h : ElliottHalberstamConjecturePsi) :
    BombieriVinogradovStatementPsi :=
  fun θ hθ ↦ h θ (by linarith)

end ElliottHalberstam
end

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

/-- Bombieri–Vinogradov in the `π` form, assuming Siegel–Walfisz. -/
theorem bombieriVinogradovPi_of_siegelWalfisz (hSW : SiegelWalfiszStatement) :
    BombieriVinogradovStatement :=
  bombieriVinogradovStatement_iff_psi.2 (bombieriVinogradov_of_siegelWalfisz hSW)

end ElliottHalberstam
end

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

/-- Bombieri–Vinogradov (π form) from the Siegel–Walfisz bound for character sums. -/
theorem bombieriVinogradovPi_of_char (h : SiegelWalfiszCharStatement) :
    BombieriVinogradovStatement :=
  bombieriVinogradovPi_of_siegelWalfisz (siegelWalfisz_of_char h)

end ElliottHalberstam
end

section
open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- **Siegel's theorem implies the Bombieri–Vinogradov theorem** (π form). -/
theorem bombieriVinogradovPi_of_siegel (hS : SiegelStatement) : BombieriVinogradovStatement :=
  bombieriVinogradovPi_of_char (siegelWalfiszChar_of_siegel hS)

end ElliottHalberstam
end

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
open ElliottHalberstam in
theorem solution : BombieriVinogradovStatement := bombieriVinogradovPi_of_siegel siegel
