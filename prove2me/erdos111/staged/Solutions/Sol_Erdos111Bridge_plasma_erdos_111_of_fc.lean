import Mathlib
import Definitions.Def_E111_Bridge
import Theorems.Thm_Plasma_chromaticCardinal_eq
import Theorems.Thm_Erdos111Bridge_hG_le_h
import Theorems.Thm_Erdos111Bridge_h_le_hG

universe u

section
open Filter Cardinal SimpleGraph Set
open scoped Cardinal


namespace FC

end FC

namespace Plasma

end Plasma

namespace Erdos111Bridge

open Plasma FC

variable {V : Type*} {G : SimpleGraph V}

end Erdos111Bridge

namespace Erdos111Bridge

open Plasma FC

/-- **The two `h`-functions agree for every `n ≥ 1`.** -/
theorem h_eq_hG {V : Type*} (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n) : h G n = hG G n :=
  le_antisymm (h_le_hG G n hn) (hG_le_h G n hn)

end Erdos111Bridge
end

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Erdos111Bridge
open Plasma FC
theorem solution (hF : FC.Erdos111Statement) : Plasma.Erdos111Statement := by
  intro V G hG1
  have hF' := hF V G (by rw [← Plasma.chromaticCardinal_eq]; exact hG1)
  refine hF'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [h_eq_hG G n hn]
