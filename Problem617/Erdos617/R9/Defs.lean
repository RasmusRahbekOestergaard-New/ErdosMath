import Erdos617.R8.Defs

/-!
# Erdős Problem 617, r = 9: basic definitions

Ten-set caps, nine-cliques and the minimum-degree accounting for nine colours. Edge counts are
doubled. The colour-independent lemmas (complements, averaging, plain accounting) come from the
r = 8 development.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617.R9

open Erdos617
open Erdos617.R8 (dg_add_dg_compl P_add_P_compl indep_compl_iff clq_compl_iff
  exists_subset_avg_ge accounting0)

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- Every ten vertices of `W` span at most 37 edges. -/
def Cap10 (W : Finset V) : Prop := ∀ S ⊆ W, S.card = 10 → P G S ≤ 74

variable (G) in
/-- `W` contains a clique on nine vertices. -/
def HasK9 (W : Finset V) : Prop := ∃ B ⊆ W, B.card = 9 ∧ Clq G B

lemma Cap10.mono {W W' : Finset V} (h : Cap10 G W) (hW : W' ⊆ W) : Cap10 G W' :=
  fun S hS hc => h S (hS.trans hW) hc

lemma HasK9.mono {W W' : Finset V} (h : HasK9 G W') (hW : W' ⊆ W) : HasK9 G W := by
  obtain ⟨B, hB, hc, hq⟩ := h; exact ⟨B, hB.trans hW, hc, hq⟩

/-- A vertex outside a nine-clique has at most one neighbour in it. -/
lemma Cap10.dg_clq9_le_one {W B : Finset V} (hA : Cap10 G W) (hBW : B ⊆ W) (hB : B.card = 9)
    (hq : Clq G B) {x : V} (hx : x ∈ W) (hxB : x ∉ B) : dg G x B ≤ 1 := by
  have h10 : (insert x B).card = 10 := by rw [Finset.card_insert_of_notMem hxB, hB]
  have := hA _ (Finset.insert_subset hx hBW) h10
  rw [P_insert hxB, P_of_clq hq, hB] at this
  omega

/-- A ten-vertex clique violates the cap. -/
lemma Cap10.not_clq10 {W S : Finset V} (hA : Cap10 G W) (hS : S ⊆ W) (hc : 10 ≤ S.card) :
    ¬ Clq G S := by
  intro hq
  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (s := S) (n := 10) hc
  have := hA T (hTS.trans hS) hTc
  rw [P_of_clq (hq.mono hTS), hTc] at this
  omega

/-- Removing a nine-clique lowers the independence number. -/
lemma peel9_alpha {W B : Finset V} {s : ℕ} (hA : Cap10 G W) (hα : AlphaLe G W (s + 1))
    (hs : s ≤ 7) (hBW : B ⊆ W) (hB : B.card = 9) (hq : Clq G B) : AlphaLe G (W \ B) s := by
  intro I hI hInd
  have hIW : I ⊆ W := hI.trans Finset.sdiff_subset
  have hIc : I.card ≤ s + 1 := hα I hIW hInd
  set T := I.biUnion (fun x => B.filter (G.Adj x)) with hT
  have hTc : T.card ≤ I.card := by
    calc T.card ≤ ∑ x ∈ I, (B.filter (G.Adj x)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ I, 1 := Finset.sum_le_sum (fun x hx => by
          rw [← dg_eq_card]
          exact hA.dg_clq9_le_one hBW hB hq (hIW hx) (Finset.mem_sdiff.mp (hI hx)).2)
      _ = I.card := by simp
  obtain ⟨b, hbB, hbT⟩ : ∃ b ∈ B, b ∉ T := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_le_card (show B ⊆ T from hcon)
    omega
  have hbI : b ∉ I := fun h => (Finset.mem_sdiff.mp (hI h)).2 hbB
  have hInd' : Indep G (insert b I) := by
    refine indep_insert hInd (fun x hx hadj => hbT ?_)
    rw [hT, Finset.mem_biUnion]
    exact ⟨x, hx, Finset.mem_filter.mpr ⟨hbB, hadj.symm⟩⟩
  have := hα _ (Finset.insert_subset (hBW hbB) hIW) hInd'
  rw [Finset.card_insert_of_notMem hbI] at this
  omega

lemma peel9_P {W B : Finset V} (hBW : B ⊆ W) (hB : B.card = 9) (hq : Clq G B) :
    P G (W \ B) + 72 ≤ P G W := by
  have := P_union (G := G) (Finset.disjoint_sdiff : Disjoint B (W \ B))
  rw [Finset.union_sdiff_of_subset hBW, P_of_clq hq, hB] at this
  omega

lemma peel9_card {W B : Finset V} (hBW : B ⊆ W) (hB : B.card = 9) :
    (W \ B).card + 9 = W.card := by
  have := Finset.card_sdiff_add_card_eq_card hBW
  omega

/-! ### Minimum-degree accounting -/

/-- The doubled upper bound on the edges inside the neighbourhood of a minimum-degree vertex. -/
def pnMax9 (d : ℕ) : ℕ := if d < 8 then d * (d - 1) else if d = 8 then 54 else 7 * d * (d - 1) / 9

/-- The doubled gain from deleting a closed neighbourhood of a minimum-degree vertex. -/
def gain9 (d : ℕ) : ℕ := 2 * (d * d) - pnMax9 d

lemma pn_le_pnMax9 {v : V} {W : Finset V} (hv : v ∈ W) (hA : Cap10 G W) (hK : ¬ HasK9 G W) :
    P G (nb G v W) ≤ pnMax9 (dg G v W) := by
  set d := dg G v W with hd
  have hNc : (nb G v W).card = d := card_nb v W
  have hle := P_le (G := G) (nb G v W)
  rw [hNc] at hle
  unfold pnMax9
  split_ifs with h7 h7'
  · exact hle
  · -- `N` is not a clique, else `N ∪ {v}` is a nine-clique
    by_contra hgt
    push Not at hgt
    have hev := P_even (G := G) (nb G v W)
    rw [h7'] at hle hNc
    have hq : Clq G (nb G v W) := clq_of_P (by rw [hNc]; obtain ⟨k, hk⟩ := hev; omega)
    have hvN := v_not_mem_nb (G := G) v W
    have hq' : Clq G (insert v (nb G v W)) :=
      clq_insert hq (fun x hx _ => (mem_nb.mp hx).2)
    exact hK ⟨insert v (nb G v W), Finset.insert_subset hv (nb_subset v W),
      by rw [Finset.card_insert_of_notMem hvN, hNc], hq'⟩
  · -- average the cap over nine-subsets of `N`
    have h9 : 9 ≤ (nb G v W).card := by omega
    obtain ⟨S, hSN, hSc, hS⟩ := exists_subset_avg_ge (G := G) (nb G v W) 9 h9
    have hvS : v ∉ S := fun h => v_not_mem_nb v W (hSN h)
    have h10 : (insert v S).card = 10 := by rw [Finset.card_insert_of_notMem hvS, hSc]
    have hcap := hA _ (Finset.insert_subset hv ((hSN.trans (nb_subset v W)))) h10
    rw [P_insert hvS] at hcap
    have hdvS : dg G v S = 9 := by
      rw [dg_eq_card_of_clq (fun x hx => (mem_nb.mp (hSN hx)).2), hSc]
    rw [hdvS] at hcap
    rw [hNc] at hS
    have hPS : P G S ≤ 56 := by omega
    have h16 : 16 * (d * (d - 1)) ≤ (d * (d - 1) - P G (nb G v W)) * 72 := by
      have : 16 ≤ 9 * (9 - 1) - P G S := by omega
      calc 16 * (d * (d - 1)) ≤ (9 * (9 - 1) - P G S) * (d * (d - 1)) :=
            Nat.mul_le_mul_right _ this
        _ ≤ _ := hS
    have h4 : P G (nb G v W) * 9 ≤ 7 * (d * (d - 1)) := by
      generalize d * (d - 1) = X at *
      generalize P G (nb G v W) = pN at *
      omega
    have e3 : 7 * d * (d - 1) = 7 * (d * (d - 1)) := by ring
    rw [e3]
    omega

/-- The accounting step: `P(nn) + gain9 d ≤ P W` for a minimum-degree vertex. -/
lemma accounting9 {v : V} {W : Finset V} (hv : v ∈ W) (hmin : ∀ x ∈ W, dg G v W ≤ dg G x W)
    (hA : Cap10 G W) (hK : ¬ HasK9 G W) :
    P G (nn G v W) + gain9 (dg G v W) ≤ P G W := by
  have h1 := mindeg_sum (G := G) hv hmin
  have h2 := pn_le_pnMax9 (G := G) hv hA hK
  have h3 := P_le (G := G) (nb G v W)
  rw [card_nb] at h3
  rw [P_split (G := G) hv]
  unfold gain9
  generalize dg G v W = d at *
  generalize P G (nb G v W) = pN at *
  omega

end Erdos617.R9
