import Erdos617.Pairs

/-!
# Erdős Problem 617, r = 6: the 18- and 19-vertex clique lemmas

* `P3`  (Sneiderman, Proposition 3.1): admissible, 18 vertices, `α ≤ 3`, at most 55 edges
  ⟹ `K6`.
* `Q19` (Sneiderman, Proposition 4.1): admissible, 19 vertices, `α ≤ 3`, at most 66 edges
  ⟹ `K6`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Five pairwise adjacent neighbours of `v` give a `K6`. -/
lemma k6_of_nb {W S : Finset V} {v : V} (hv : v ∈ W) (hS : S ⊆ nb G v W) (hc : 5 ≤ S.card)
    (hq : Clq G S) : HasK6 G W := by
  have hvS : v ∉ S := fun h => v_not_mem_nb v W (hS h)
  have hq' : Clq G (insert v S) := clq_insert hq (fun x hx _ => (mem_nb.mp (hS hx)).2)
  exact hasK6_of_clq (Finset.insert_subset hv (hS.trans (nb_subset v W)))
    (by rw [Finset.card_insert_of_notMem hvS]; omega) hq'

lemma all_adj_of_dg {v : V} {O : Finset V} (h : dg G v O = O.card) : ∀ r ∈ O, G.Adj v r := by
  intro r hr
  by_contra hn
  have h2 : dg G v O = dg G v (O.erase r) := by
    conv_lhs => rw [← Finset.insert_erase hr]
    unfold dg; rw [Finset.sum_insert (Finset.notMem_erase r O)]; simp [hn]
  have := dg_le_card (G := G) v (O.erase r)
  rw [Finset.card_erase_of_mem hr] at this
  have : 0 < O.card := Finset.card_pos.mpr ⟨r, hr⟩
  omega

lemma dg_clq_self {O : Finset V} (hq : Clq G O) {r : V} (hr : r ∈ O) : dg G r O = O.card - 1 := by
  rw [← dg_erase_self, dg_eq_card_of_clq, Finset.card_erase_of_mem hr]
  intro w hw
  exact hq r hr w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm

/-- The degree-five step shared by `P3` and `Q19`. -/
lemma pair5 {W : Finset V} {v p q : V} (hv : v ∈ W) (hmin : ∀ x ∈ W, 5 ≤ dg G x W)
    (hp : p ∈ nb G v W) (hq : q ∈ nb G v W) (hpq : p ≠ q) (npq : ¬ G.Adj p q)
    (hd : dg G v W = 5) :
    2 * (dg G p (nn G v W) + dg G q (nn G v W)) + 18
      ≤ P G (nb G v W) + 2 * cr G (nb G v W) (nn G v W) := by
  have hNc : (nb G v W).card = 5 := by rw [card_nb, hd]
  have hOc : (rest2 (nb G v W) p q).card = 3 := by have := card_rest2 hp hq hpq; omega
  have hPN := P_rest2 (G := G) hp hq hpq
  simp only [npq, if_false, mul_zero, add_zero] at hPN
  have hX : cr G (nb G v W) (nn G v W) = dg G p (nn G v W) + dg G q (nn G v W)
      + ∑ o ∈ rest2 (nb G v W) p q, dg G o (nn G v W) := by
    unfold cr; exact sum_rest2 hp hq hpq _
  have hO : ∀ o ∈ rest2 (nb G v W) p q, 4 ≤ dg G o (nb G v W) + dg G o (nn G v W) := by
    intro o ho
    have hoN := rest2_subset _ p q ho
    have := dg_split (G := G) hv hoN
    have := hmin o (nb_subset v W hoN)
    omega
  have hsum : 4 * 3 ≤ ∑ o ∈ rest2 (nb G v W) p q, (dg G o (nb G v W) + dg G o (nn G v W)) := by
    calc 4 * 3 = ∑ _o ∈ rest2 (nb G v W) p q, 4 := by rw [Finset.sum_const, smul_eq_mul, hOc]
      _ ≤ _ := Finset.sum_le_sum hO
  rw [Finset.sum_add_distrib] at hsum
  have hcr := cr_rest2_N (G := G) hp hq hpq
  unfold cr at hcr
  have hPO := P_le (G := G) (rest2 (nb G v W) p q)
  rw [hOc] at hPO
  omega

/-! ### The 18-vertex lemma -/

theorem P3 {W : Finset V} (hA : Adm G W) (hc : W.card = 18) (hα : AlphaLe G W 3)
    (hP : P G W ≤ 110) : HasK6 G W := by
  by_contra hK
  obtain ⟨v, hv, hmin⟩ := exists_mindeg (G := G) (W := W) (Finset.card_pos.mp (by omega))
  have hmd := mindeg_le (G := G) hv hmin
  rw [hc] at hmd
  have hUα : AlphaLe G (nn G v W) 2 := alpha_nn hv hα
  have hUK : ¬ HasK6 G (nn G v W) := fun h => hK (h.mono (nn_subset v W))
  have hUc : (nn G v W).card = 17 - dg G v W := by have := card_split (G := G) hv; omega
  have hPU := P_ge_of_alpha2 hUα hUK
  rw [hUc] at hPU
  have hacc := accounting (G := G) hv hmin
  have hsplit := P_split (G := G) hv
  have hNc : (nb G v W).card = dg G v W := card_nb v W
  have hNq : dg G v W ≥ 5 → ¬ Clq G (nb G v W) :=
    fun h5 hq => hK (k6_of_nb hv subset_rfl (by omega) hq)
  have hd6 : dg G v W ≤ 6 := by omega
  by_cases hd4 : dg G v W ≤ 4
  · generalize dg G v W = d at hacc hPU hd4
    interval_cases d <;> simp at hacc hPU <;> omega
  by_cases hd5 : dg G v W = 5
  · obtain ⟨p, hp, q, hq, hpq, npq⟩ := exists_nonadj_pair (hNq (by omega))
    have h5 := pair5 (G := G) hv (fun x hx => hd5 ▸ hmin x hx) hp hq hpq npq hd5
    have hcov := cover_two (nn_subset v W) (nb_subset v W hp) (nb_subset v W hq)
      (Finset.disjoint_left.mp (disjoint_nb_nn v W) hp)
      (Finset.disjoint_left.mp (disjoint_nb_nn v W) hq) hpq npq hα hK
    rw [hUc, hd5] at hcov
    rw [hd5] at hPU hsplit
    omega
  have hd6' : dg G v W = 6 := by omega
  -- the degree-six case
  have hU58 := P_ge_58 (by rw [hUc, hd6']) hUα hUK
  have hcap := local_cap hA hv hd6'
  have hms := mindeg_sum (G := G) hv hmin
  rw [hd6'] at hms
  rw [hd6'] at hsplit
  have hPN : P G (nb G v W) = 20 := by omega
  have hX : cr G (nb G v W) (nn G v W) = 10 := by omega
  -- every neighbour has exactly five neighbours outside `v`
  have hle : ∀ a ∈ nb G v W, 5 ≤ dg G a (nn G v W) + dg G a (nb G v W) := by
    intro a ha
    have := dg_split (G := G) hv ha
    have := hmin a (nb_subset v W ha)
    omega
  have hsum : ∑ a ∈ nb G v W, (dg G a (nn G v W) + dg G a (nb G v W))
      = ∑ _a ∈ nb G v W, 5 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hNc, hd6']
    unfold P cr at hPN hX; omega
  have hex : ∀ a ∈ nb G v W, dg G a (nn G v W) + dg G a (nb G v W) = 5 :=
    (Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm |> fun h a ha => (h a ha).symm
  -- non-adjacent pairs have small degree sums inside `N`
  have hpair : ∀ p ∈ nb G v W, ∀ q ∈ nb G v W, p ≠ q → ¬ G.Adj p q →
      dg G p (nb G v W) + dg G q (nb G v W) ≤ 4 := by
    intro p hp q hq hpq npq
    have hcov := cover_two (nn_subset v W) (nb_subset v W hp) (nb_subset v W hq)
      (Finset.disjoint_left.mp (disjoint_nb_nn v W) hp)
      (Finset.disjoint_left.mp (disjoint_nb_nn v W) hq) hpq npq hα hK
    rw [hUc, hd6'] at hcov
    have := hex p hp; have := hex q hq
    omega
  have hNq' : ¬ Clq G (nb G v W) := hNq (by omega)
  obtain ⟨p, hp, q, hq, hpq, npq⟩ := exists_nonadj_pair hNq'
  have hOc : (rest2 (nb G v W) p q).card = 4 := by have := card_rest2 hp hq hpq; omega
  have hPNr := P_rest2 (G := G) hp hq hpq
  simp only [npq, if_false, mul_zero, add_zero] at hPNr
  have hdp : dg G p (nb G v W) = dg G p (rest2 (nb G v W) p q) := by
    have := dg_rest2 (G := G) (x := p) hp hq hpq; simp [npq] at this; omega
  have hdq : dg G q (nb G v W) = dg G q (rest2 (nb G v W) p q) := by
    have := dg_rest2 (G := G) (x := q) hp hq hpq
    simp [G.adj_comm q p, npq] at this; omega
  have hpq4 := hpair p hp q hq hpq npq
  have hPO := P_le (G := G) (rest2 (nb G v W) p q)
  rw [hOc] at hPO
  have hPO12 : P G (rest2 (nb G v W) p q) = 12 := by omega
  have hOq : Clq G (rest2 (nb G v W) p q) := clq_of_P (by rw [hOc]; omega)
  have hOsub : (rest2 (nb G v W) p q) ⊆ (nb G v W) := rest2_subset (nb G v W) p q
  have hpO := p_not_mem_rest2 (nb G v W) p q
  have hqO := q_not_mem_rest2 (nb G v W) p q
  have hpO4 := dg_le_card (G := G) p (rest2 (nb G v W) p q)
  have hqO4 := dg_le_card (G := G) q (rest2 (nb G v W) p q)
  -- if `p` or `q` sees all of `(rest2 (nb G v W) p q)`, we have a `K6`
  have star : ∀ x ∈ (nb G v W), x ∉ (rest2 (nb G v W) p q) → dg G x (rest2 (nb G v W) p q) = 4 → False := by
    intro x hx hxO h4
    have hq' : Clq G (insert x (rest2 (nb G v W) p q)) :=
      clq_insert hOq (fun y hy _ => all_adj_of_dg (by rw [h4, hOc]) y hy)
    exact hK (k6_of_nb hv (Finset.insert_subset hx hOsub)
      (by rw [Finset.card_insert_of_notMem hxO]; omega) hq')
  have hp3 : dg G p (rest2 (nb G v W) p q) ≤ 3 := by
    by_contra h; exact star p hp hpO (by omega)
  have hq3 : dg G q (rest2 (nb G v W) p q) ≤ 3 := by
    by_contra h; exact star q hq hqO (by omega)
  -- a non-neighbour of `p` (resp. `q`) in `(rest2 (nb G v W) p q)` has three neighbours in `(rest2 (nb G v W) p q)`
  have other : ∀ x ∈ (nb G v W), x ∉ (rest2 (nb G v W) p q) → dg G x (rest2 (nb G v W) p q) ≤ 3 → dg G x (nb G v W) ≤ 1 := by
    intro x hx hxO h3
    obtain ⟨r, hr, nr⟩ := exists_nonadj (G := G) (v := x) (O := rest2 (nb G v W) p q) (by omega)
    have hrN := hOsub hr
    have hxr : x ≠ r := fun h => hxO (h ▸ hr)
    have := hpair x hx r hrN hxr nr
    have hr3 : 3 ≤ dg G r (nb G v W) := by
      have := dg_clq_self hOq hr
      have := dg_mono (G := G) (v := r) hOsub
      omega
    omega
  have := other p hp hpO hp3
  have := other q hq hqO hq3
  omega

end Erdos617
