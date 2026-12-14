import Erdos617.R9.Floors
import Erdos617.R8.Cover

/-!
# Erdős Problem 617, r = 9: the ladder

No set of the family has independence number at most two and 18 vertices, or independence
number at most three and 28 vertices. The first case is the equality case of the counting: the
complement is then 8-regular and triangle-free with independence number at most eight, which
`no_regular18` excludes by a short direct argument.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Erdos617.R9

open Erdos617
open Erdos617.R8 (TriFree dg_pos_of_adj' dg_add_le_of_adj_on dg_add_dg_compl P_add_P_compl
  indep_compl_iff clq_compl_iff)

variable {V : Type*} [DecidableEq V]

section regular

variable {L : SimpleGraph V} [DecidableRel L.Adj]

lemma nb_indep' {B : Finset V} (hT : TriFree L B) {z : V} (hz : z ∈ B) : Indep L (nb L z B) := by
  intro x hx y hy hxy hadj
  rw [mem_nb] at hx hy
  exact hT z hz x hx.1 y hy.1 hx.2 hadj hy.2

/-- **No 8-regular triangle-free graph on 18 vertices has independence number at most eight.**
Take an edge `xy` and let `X = N(y)`, `Y = N(x)`, two disjoint independent 8-sets, and `R` the
two other vertices. A vertex `u ∈ R` has a neighbour `a ∈ X` and a neighbour `b ∈ Y` (else `X`
or `Y` grows to an independent 9-set). The neighbours of `a` lie in `Y ∪ R` and avoid `N(u)`,
so `u` has at most two neighbours in `Y`; likewise at most two in `X`, so `deg u ≤ 5`. -/
theorem no_regular18 {B : Finset V} (hT : TriFree L B) (hα : AlphaLe L B 8) (hB : B.card = 18)
    (hreg : ∀ x ∈ B, dg L x B = 8) : False := by
  obtain ⟨x, hx⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
  have hxpos : 0 < (B.filter (L.Adj x)).card := by rw [← dg_eq_card, hreg x hx]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hxpos
  rw [Finset.mem_filter] at hy
  obtain ⟨hyB, hxy⟩ := hy
  set X := nb L y B with hXdef
  set Y := nb L x B with hYdef
  have hXB : X ⊆ B := nb_subset y B
  have hYB : Y ⊆ B := nb_subset x B
  have hXc : X.card = 8 := by rw [card_nb, hreg y hyB]
  have hYc : Y.card = 8 := by rw [card_nb, hreg x hx]
  have hXI : Indep L X := nb_indep' hT hyB
  have hYI : Indep L Y := nb_indep' hT hx
  have hXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro z hzX hzY
    rw [mem_nb] at hzX hzY
    exact hT x hx y hyB z hzX.1 hxy hzX.2 hzY.2
  have hUB : X ∪ Y ⊆ B := Finset.union_subset hXB hYB
  set R := B \ (X ∪ Y) with hRdef
  have hRc : R.card = 2 := by
    rw [hRdef, Finset.card_sdiff_of_subset hUB, Finset.card_union_of_disjoint hXY, hXc, hYc, hB]
  have hdec : ∀ v, dg L v B = dg L v X + dg L v Y + dg L v R := by
    intro v
    conv_lhs => rw [← Finset.union_sdiff_of_subset hUB]
    rw [dg_union Finset.disjoint_sdiff, dg_union hXY]
  obtain ⟨u, hu⟩ : R.Nonempty := Finset.card_pos.mp (by omega)
  have huB : u ∈ B := (Finset.mem_sdiff.mp hu).1
  have huXY : u ∉ X ∪ Y := (Finset.mem_sdiff.mp hu).2
  rw [Finset.mem_union, not_or] at huXY
  -- `u` has a neighbour in each of `X` and `Y`
  have hgrow : ∀ Z : Finset V, Z ⊆ B → Z.card = 8 → Indep L Z → u ∉ Z → 1 ≤ dg L u Z := by
    intro Z hZB hZc hZI huZ
    by_contra h0
    have hI : Indep L (insert u Z) :=
      indep_insert hZI (fun w hw hadj => by have := dg_pos_of_adj' hw hadj; omega)
    have := hα _ (Finset.insert_subset huB hZB) hI
    rw [Finset.card_insert_of_notMem huZ, hZc] at this
    omega
  have hsX := hgrow X hXB hXc hXI huXY.1
  have hsY := hgrow Y hYB hYc hYI huXY.2
  -- a neighbour of `u` in one side bounds `u`'s degree into the other side
  have hRle : ∀ v, dg L v R ≤ 2 := fun v => by rw [← hRc]; exact dg_le_card _ _
  have hbound : ∀ Z Z' : Finset V, Z ⊆ B → Z' ⊆ B → Z'.card = 8 → Indep L Z →
      (∀ v, dg L v B = dg L v Z + dg L v Z' + dg L v R) → 1 ≤ dg L u Z → dg L u Z' ≤ 2 := by
    intro Z Z' hZB hZ'B hZ'c hZI hdecZ hpos
    rw [dg_eq_card] at hpos
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at ha
    have haB := hZB ha.1
    have h1 := dg_add_le_of_adj_on hT hZ'B haB huB ha.2.symm
    have h2 : dg L a Z = 0 := dg_eq_zero_of (fun w hw hadj =>
      hZI a ha.1 w hw (fun h => by subst h; exact L.irrefl hadj) hadj)
    have h3 := hdecZ a
    have h4 := hreg a haB
    have h5 := hRle a
    omega
  have htY := hbound X Y hXB hYB hYc hXI hdec hsX
  have htX := hbound Y X hYB hXB hXc hYI (fun v => by rw [hdec v]; ring) hsY
  have huR : dg L u R ≤ 1 := by
    have h := dg_le_card_erase (G := L) hu
    rw [hRc] at h; exact h
  have := hdec u
  have := hreg u huB
  omega

end regular

variable {G : SimpleGraph V} [DecidableRel G.Adj]

lemma Fam.exists_card {a : ℕ} {W : Finset V} (h : Fam G a W) {n : ℕ} (hn : n ≤ W.card) :
    ∃ W' ⊆ W, W'.card = n ∧ Fam G a W' := by
  obtain ⟨W', hW', hc⟩ := Finset.exists_subset_card_eq hn
  exact ⟨W', hW', hc, h.mono hW'⟩

/-- A lower bound on every degree gives a lower bound on `P`. -/
lemma P_ge_of_dg {W : Finset V} {d : ℕ} (h : ∀ x ∈ W, d ≤ dg G x W) : W.card * d ≤ P G W := by
  rw [P_eq_sum]
  calc W.card * d = ∑ _x ∈ W, d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum h

lemma t9_18 : t9 18 = 18 := by decide
lemma t9_28 : t9 28 = 60 := by decide

theorem empty2 (W : Finset V) (hW : Fam G 2 W) (hc : 18 ≤ W.card) : False := by
  obtain ⟨W, -, hc, hW⟩ := hW.exists_card hc
  obtain ⟨hA, hD, hα, hK⟩ := hW
  -- every vertex has at least nine neighbours
  have hdg : ∀ x ∈ W, 9 ≤ dg G x W := by
    intro x hx
    have hq := nn_clq hx hα
    have : (nn G x W).card ≤ 8 := by
      by_contra h
      obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (s := nn G x W) (n := 9) (by omega)
      exact hK ⟨B, hB.trans (nn_subset x W), hBc, hq.mono hB⟩
    have := card_split (G := G) hx
    omega
  have hP := P_ge_of_dg hdg
  have hDW := hD W subset_rfl
  rw [hc, t9_18] at hDW
  rw [hc] at hP
  -- so every degree is exactly nine
  have hdg9 : ∀ x ∈ W, dg G x W = 9 := by
    intro x hx
    by_contra hne
    have hlt : ∑ _y ∈ W, 9 < ∑ y ∈ W, dg G y W :=
      Finset.sum_lt_sum hdg ⟨x, hx, by have := hdg x hx; omega⟩
    rw [Finset.sum_const, smul_eq_mul, hc, ← P_eq_sum] at hlt
    omega
  -- the complement
  have hreg : ∀ x ∈ W, dg Gᶜ x W = 8 := by
    intro x hx
    have := dg_add_dg_compl (G := G) hx
    rw [hdg9 x hx, hc] at this; omega
  have hT : TriFree Gᶜ W := by
    intro x hx y hy w hw hxy hyw hxw
    have hI : Indep G {x, y, w} := by
      rw [← clq_compl_iff]
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact absurd rfl huv | assumption | exact SimpleGraph.Adj.symm ‹_›
    have hne1 : x ≠ y := Gᶜ.ne_of_adj hxy
    have hne2 : y ≠ w := Gᶜ.ne_of_adj hyw
    have hne3 : x ≠ w := Gᶜ.ne_of_adj hxw
    have := hα _ (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption) hI
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne3]),
      Finset.card_insert_of_notMem (by simp [hne2]), Finset.card_singleton] at this
    omega
  have hαL : AlphaLe Gᶜ W 8 := by
    intro S hS hI
    rw [indep_compl_iff] at hI
    by_contra h
    obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (s := S) (n := 9) (by omega)
    exact hK ⟨B, hB.trans hS, hBc, hI.mono hB⟩
  exact no_regular18 hT hαL hc hreg

/-- One ladder step: if no set of level `a` has `n` vertices, every vertex of a level-`a+1` set
misses fewer than `n` others. -/
lemma dg_ge_of_empty {a n : ℕ} (E : ∀ W : Finset V, Fam G a W → n ≤ W.card → False)
    {W : Finset V} (hW : Fam G (a + 1) W) : ∀ x ∈ W, W.card - n ≤ dg G x W := by
  intro x hx
  have h1 : (nn G x W).card < n := by
    by_contra h; exact E _ (fam_nn hW hx) (by omega)
  have := card_split (G := G) hx
  omega

theorem empty3 (W : Finset V) (hW : Fam G 3 W) (hc : 28 ≤ W.card) : False := by
  obtain ⟨W, -, hc, hW⟩ := hW.exists_card hc
  have hdg := dg_ge_of_empty (a := 2) (n := 18) empty2 hW
  rw [hc] at hdg
  have hP := P_ge_of_dg hdg
  have hDW := hW.2.1 W subset_rfl
  rw [hc, t9_28] at hDW
  rw [hc] at hP
  omega

end Erdos617.R9
