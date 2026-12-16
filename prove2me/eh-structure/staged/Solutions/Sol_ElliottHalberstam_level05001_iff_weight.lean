import Mathlib
import Definitions.Def_EH_Level05005
import Theorems.Thm_ElliottHalberstam_ehLevel_iff_exceptionalWeight

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution :
    EHLevel (5001 / 10000) ↔ ExceptionalWeightBound referenceLevel (5001 / 10000) :=
  ehLevel_iff_exceptionalWeight (by norm_num [referenceLevel]) (by norm_num)
