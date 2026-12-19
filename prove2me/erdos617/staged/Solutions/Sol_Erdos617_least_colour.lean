import Mathlib
import Definitions.Def_E617_Main
import Theorems.Thm_Erdos617_exists_subset_avg
import Theorems.Thm_Erdos617_accounting
import Theorems.Thm_Erdos617_T31

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

lemma dg_eq_card (v : V) (W : Finset V) : dg G v W = (W.filter (G.Adj v)).card := by
  rw [dg, Finset.card_filter]

lemma dg_self_insert {v : V} {W : Finset V} : dg G v (insert v W) = dg G v W := by
  by_cases hv : v ∈ W
  · rw [Finset.insert_eq_of_mem hv]
  · unfold dg; rw [Finset.sum_insert hv]; simp

lemma dg_erase_self (v : V) (W : Finset V) : dg G v (W.erase v) = dg G v W := by
  by_cases hv : v ∈ W
  · conv_rhs => rw [← Finset.insert_erase hv]
    rw [dg_self_insert]
  · rw [Finset.erase_eq_of_notMem hv]

lemma dg_eq_card_of_clq {v : V} {W : Finset V} (h : ∀ w ∈ W, G.Adj v w) : dg G v W = W.card := by
  rw [dg_eq_card, Finset.filter_true_of_mem h]

lemma P_of_clq {W : Finset V} (h : Clq G W) : P G W = W.card * (W.card - 1) := by
  unfold P cr
  calc ∑ a ∈ W, dg G a W = ∑ _a ∈ W, (W.card - 1) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [← dg_erase_self, dg_eq_card_of_clq, Finset.card_erase_of_mem ha]
        intro w hw
        exact h a ha w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

lemma AlphaLe.mono {W W' : Finset V} {s : ℕ} (h : AlphaLe G W s) (hW : W' ⊆ W) :
    AlphaLe G W' s :=
  fun S hS hI => h S (hS.trans hW) hI

lemma Adm.mono {W W' : Finset V} (h : Adm G W) (hW : W' ⊆ W) : Adm G W' :=
  fun S hS hc => h S (hS.trans hW) hc

lemma indep_insert {v : V} {S : Finset V} (hS : Indep G S) (hv : ∀ x ∈ S, ¬ G.Adj v x) :
    Indep G (insert v S) := by
  intro x hx y hy hxy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact hv y hy
  · exact fun h => hv x hx h.symm
  · exact hS x hx y hy hxy

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma nn_subset (v : V) (W : Finset V) : nn G v W ⊆ W :=
  (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)

lemma mem_nb {v x : V} {W : Finset V} : x ∈ nb G v W ↔ x ∈ W ∧ G.Adj v x := by
  unfold nb; rw [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨fun e => by subst e; exact G.irrefl h', h⟩, h'⟩

lemma mem_nn {v x : V} {W : Finset V} : x ∈ nn G v W ↔ x ∈ W ∧ x ≠ v ∧ ¬ G.Adj v x := by
  unfold nn; rw [Finset.mem_filter, Finset.mem_erase]; tauto

lemma v_not_mem_nb (v : V) (W : Finset V) : v ∉ nb G v W := by
  rw [mem_nb]; exact fun h => G.irrefl h.2

lemma v_not_mem_nn (v : V) (W : Finset V) : v ∉ nn G v W := by
  rw [mem_nn]; exact fun h => h.2.1 rfl

lemma disjoint_nb_nn (v : V) (W : Finset V) : Disjoint (nb G v W) (nn G v W) := by
  rw [Finset.disjoint_left]; intro x h1 h2; rw [mem_nb] at h1; rw [mem_nn] at h2; exact h2.2.2 h1.2

lemma card_nb (v : V) (W : Finset V) : (nb G v W).card = dg G v W := by
  rw [← dg_erase_self, dg_eq_card]; rfl

lemma split_eq {v : V} {W : Finset V} (hv : v ∈ W) :
    W = insert v (nb G v W ∪ nn G v W) := by
  ext x
  rw [Finset.mem_insert, Finset.mem_union, mem_nb, mem_nn]
  constructor
  · intro hx
    by_cases h : x = v
    · left; exact h
    · right; by_cases ha : G.Adj v x
      · left; exact ⟨hx, ha⟩
      · right; exact ⟨hx, h, ha⟩
  · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩) <;> assumption

lemma card_split {v : V} {W : Finset V} (hv : v ∈ W) :
    W.card = 1 + dg G v W + (nn G v W).card := by
  conv_lhs => rw [split_eq (G := G) hv]
  rw [Finset.card_insert_of_notMem, Finset.card_union_of_disjoint (disjoint_nb_nn v W), card_nb]
  · ring
  · rw [Finset.mem_union, not_or]; exact ⟨v_not_mem_nb v W, v_not_mem_nn v W⟩

lemma alpha_nn {v : V} {W : Finset V} {s : ℕ} (hv : v ∈ W) (h : AlphaLe G W (s + 1)) :
    AlphaLe G (nn G v W) s := by
  intro S hS hI
  have hvS : v ∉ S := fun hvS => v_not_mem_nn v W (hS hvS)
  have := h (insert v S) (Finset.insert_subset hv (hS.trans (nn_subset v W)))
    (indep_insert hI (fun x hx => (mem_nn.mp (hS hx)).2.2))
  rw [Finset.card_insert_of_notMem hvS] at this; omega

/-- Existence of a minimum-degree vertex. -/
lemma exists_mindeg {W : Finset V} (hW : W.Nonempty) :
    ∃ v ∈ W, ∀ x ∈ W, dg G v W ≤ dg G x W :=
  W.exists_min_image (fun x => dg G x W) hW

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
theorem solution (hB : BrooksSix) (G : SimpleGraph (Fin 37)) [DecidableRel G.Adj]
    (hA : Adm G univ) (hαG : AlphaLe G univ 6) (hc : P G univ ≤ 222) : False := by
  obtain ⟨v, -, hmin⟩ := exists_mindeg (G := G) (W := univ) Finset.univ_nonempty
  have hmin' : ∀ x ∈ (univ : Finset (Fin 37)), dg G v univ ≤ dg G x univ := hmin
  by_cases hd5 : dg G v univ ≤ 5
  · -- the non-neighbourhood of `v` contradicts the 31-vertex bound
    have hv := Finset.mem_univ v
    have hUα : AlphaLe G (nn G v univ) 5 := alpha_nn hv hαG
    have hUA : Adm G (nn G v univ) := hA.mono (nn_subset v univ)
    have hUc : (nn G v univ).card = 36 - dg G v univ := by
      have := card_split (G := G) hv; rw [Finset.card_univ, Fintype.card_fin] at this; omega
    have hacc := accounting (G := G) hv hmin'
    obtain ⟨S, hSU, hSc, hS⟩ := exists_subset_avg (G := G) (nn G v univ) 31 (by omega)
    have hT := T31 (hUA.mono hSU) hSc (hUα.mono hSU)
    rw [hUc] at hS
    generalize dg G v univ = d at hacc hd5 hS
    interval_cases d <;> simp at hacc hS <;> omega
  · -- otherwise the colour graph is 6-regular, and Brooks's theorem applies
    have hdeg : ∀ x, dg G x univ ≤ 6 := by
      intro x
      have hsum := Finset.add_sum_erase (univ : Finset (Fin 37)) (fun y => dg G y univ)
        (Finset.mem_univ x)
      have hrest : 6 * 36 ≤ ∑ y ∈ (univ : Finset (Fin 37)).erase x, dg G y univ := by
        calc 6 * 36 = ∑ _y ∈ (univ : Finset (Fin 37)).erase x, 6 := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
          _ ≤ _ := Finset.sum_le_sum (fun y _ => by have := hmin y (Finset.mem_univ y); omega)
      have : P G univ = ∑ y ∈ (univ : Finset (Fin 37)), dg G y univ := rfl
      omega
    have hfree : G.CliqueFree 7 := by
      intro s hs
      rw [SimpleGraph.isNClique_iff] at hs
      have hq : Clq G s := fun x hx y hy hxy => hs.1 hx hy hxy
      have := hA s (Finset.subset_univ _) hs.2
      rw [P_of_clq hq, hs.2] at this
      omega
    have hdegG : ∀ x, G.degree x ≤ 6 := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
        ← dg_eq_card]
      exact hdeg x
    obtain ⟨s, hsc, hsI⟩ := hB G hfree hdegG
    have hI : Indep G s := fun x hx y hy hxy => hsI hx hy hxy
    have := hαG s (Finset.subset_univ _) hI
    omega
