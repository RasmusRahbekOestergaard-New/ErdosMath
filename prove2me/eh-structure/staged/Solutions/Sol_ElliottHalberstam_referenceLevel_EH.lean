import Mathlib
import Definitions.Def_EH_Level05005
import Theorems.Thm_ElliottHalberstam_bombieriVinogradov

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

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution : EHLevel referenceLevel :=
  bombieriVinogradov _ (by norm_num [referenceLevel])
