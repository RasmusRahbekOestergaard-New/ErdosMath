import Definitions.Def_Erdos1056
import Theorems.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 11684542 12733118, x) % 34614961 = 24340749 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
