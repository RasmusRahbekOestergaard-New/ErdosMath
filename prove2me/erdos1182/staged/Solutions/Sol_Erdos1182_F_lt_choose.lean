import Mathlib
import Definitions.Def_E1182_Basic
import Theorems.Thm_Erdos1182_not_good_of_host
import Theorems.Thm_Erdos1182_F_lt_of_not_good
import Theorems.Thm_Erdos1182_complete_not_isContained_compl_cyc

section
open Finset

namespace Erdos1182

section Tree

variable {V : Type*} {T : SimpleGraph V}

end Tree

lemma cyc_triangleFree {N : ℕ} (hN : 4 ≤ N) : ¬ (⊤ : SimpleGraph (Fin 3)).IsContained (cyc N) := by
  rintro ⟨g⟩
  have h01 := g.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
  have h02 := g.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by decide)
  have h12 := g.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide)
  simp only [cyc] at h01 h02 h12
  lia

/-- `Kₙ` is not good for `n ≥ 3`. -/
theorem complete_not_good {n : ℕ} (hn : 3 ≤ n) : ¬ IsTriangleGood (⊤ : SimpleGraph (Fin n)) :=
  not_good_of_host _ (cyc _) (cyc_triangleFree (by lia))
    (complete_not_isContained_compl_cyc (by lia))

end Erdos1182
end

open Finset
open Erdos1182
theorem solution {n : ℕ} (hn : 3 ≤ n) : F n < n.choose 2 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by lia⟩⟩
  have h := F_lt_of_not_good (by lia) (⊤ : SimpleGraph (Fin n)) SimpleGraph.connected_top
    (complete_not_good hn)
  rwa [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at h
