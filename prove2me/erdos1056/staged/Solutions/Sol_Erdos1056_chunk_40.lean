import Definitions.Def_Erdos1056
import Theorems.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 32151277 33199853, x) % 34614961 = 23426270 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
