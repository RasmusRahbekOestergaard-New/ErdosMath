import Mathlib
import Definitions.Def_E1182_Basic
import Theorems.Thm_Erdos1182_greedy_isContained
import Theorems.Thm_Erdos1182_dichotomy

section
open Finset

namespace Erdos1182

lemma graphRamsey_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphRamsey (⊤ : SimpleGraph (Fin 3)) G = sInf (RamseySet G) := rfl

/-- In `Cᶜ`, the non-neighbours of `x` other than `x` are the `C`-neighbours of `x`. -/
lemma compl_nonnbrs {W : Type*} [Fintype W] [DecidableEq W] (C : SimpleGraph W)
    [DecidableRel C.Adj] (x : W) :
    univ.filter (fun y => y ≠ x ∧ ¬ Cᶜ.Adj x y) = univ.filter (C.Adj x) := by
  ext y
  simp only [mem_filter, mem_univ, true_and, SimpleGraph.compl_adj, not_and, not_not]
  constructor
  · rintro ⟨hne, h⟩; exact h (Ne.symm hne)
  · intro h; exact ⟨(C.ne_of_adj h).symm, fun _ => h⟩

lemma sq_mem_ramseySet {n : ℕ} (G : SimpleGraph (Fin n)) : n * n ∈ RamseySet G := by
  classical
  intro C
  rcases dichotomy C G with h | h | hdeg
  · exact Or.inl h
  · exact Or.inr h
  right
  apply greedy_isContained G Cᶜ (fun v => v.val) (n - 1) (n - 1)
  · intro u v huv h; exact G.ne_of_adj huv (Fin.ext h)
  · intro v
    calc (univ.filter (fun w => G.Adj v w ∧ w.val < v.val)).card ≤ (univ.erase v).card := by
          apply card_le_card
          intro w hw
          simp only [mem_filter, mem_univ, true_and] at hw
          exact mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm, mem_univ _⟩
      _ = n - 1 := by simp
  · intro x; rw [compl_nonnbrs]; exact hdeg x
  · simp only [Fintype.card_fin]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; nlinarith

lemma ramseySet_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) : (RamseySet G).Nonempty :=
  ⟨_, sq_mem_ramseySet G⟩

section Tree

variable {V : Type*} {T : SimpleGraph V}

end Tree

end Erdos1182
end

open Finset
open Erdos1182
theorem solution {n : ℕ} (G : SimpleGraph (Fin n))
    (H : SimpleGraph (Fin (2 * n - 1))) (hH : ¬ (⊤ : SimpleGraph (Fin 3)).IsContained H)
    (hG : ¬ G.IsContained Hᶜ) : ¬ IsTriangleGood G := by
  intro hgood
  unfold IsTriangleGood at hgood
  rw [graphRamsey_eq] at hgood
  have hmem := Nat.sInf_mem (ramseySet_nonempty G)
  rw [hgood] at hmem
  exact (hmem H).elim hH hG
