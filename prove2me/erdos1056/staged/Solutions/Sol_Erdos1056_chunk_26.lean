import Definitions.Def_Erdos1056
import Theorems.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 19833387 19897412, x) % 34614961 = 29063857 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
