import Mathlib
import Definitions.Def_E111_Bridge
import Theorems.Thm_Plasma_chromaticCardinal_eq
import Theorems.Thm_Erdos111Bridge_h_le_hG

universe u 

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Erdos111Bridge
open Plasma FC
variable {V : Type*} {G : SimpleGraph V}
theorem solution (hP : Plasma.Erdos111Statement) : FC.Erdos111Statement := by
  intro V G hG1
  have hP' := hP V G (by rw [Plasma.chromaticCardinal_eq]; exact hG1)
  refine tendsto_atTop_mono' atTop ?_ hP'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact div_le_div_of_nonneg_right (by exact_mod_cast h_le_hG G n hn) (Nat.cast_nonneg n)
