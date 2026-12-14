import Erdos617.R8.Floors
import Erdos617.R8.Star

/-!
# Erdős Problem 617, r = 8: the ladder

No set of the family has independence number at most two and 16 vertices, independence number
at most three and 25 vertices, or independence number at most four and 36 vertices. The first
case is the equality case of the counting: the complement is then 7-regular and triangle-free,
which `no_regular16` excludes.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Erdos617.R8

open Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma Fam.mono {a : ℕ} {W W' : Finset V} (h : Fam G a W) (hW : W' ⊆ W) : Fam G a W' :=
  ⟨h.1.mono hW, h.2.1.mono hW, h.2.2.1.mono hW, fun hk => h.2.2.2 (hk.mono hW)⟩

lemma Fam.exists_card {a : ℕ} {W : Finset V} (h : Fam G a W) {n : ℕ} (hn : n ≤ W.card) :
    ∃ W' ⊆ W, W'.card = n ∧ Fam G a W' := by
  obtain ⟨W', hW', hc⟩ := Finset.exists_subset_card_eq hn
  exact ⟨W', hW', hc, h.mono hW'⟩

/-- A lower bound on every degree gives a lower bound on `P`. -/
lemma P_ge_of_dg {W : Finset V} {d : ℕ} (h : ∀ x ∈ W, d ≤ dg G x W) : W.card * d ≤ P G W := by
  rw [P_eq_sum]
  calc W.card * d = ∑ _x ∈ W, d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum h

lemma t8_16 : t8 16 = 16 := by decide
lemma t8_25 : t8 25 = 54 := by decide
lemma t8_36 : t8 36 = 128 := by decide

theorem empty2 (W : Finset V) (hW : Fam G 2 W) (hc : 16 ≤ W.card) : False := by
  obtain ⟨W, -, hc, hW⟩ := hW.exists_card hc
  obtain ⟨hA, hD, hα, hK⟩ := hW
  -- every vertex has at least eight neighbours
  have hdg : ∀ x ∈ W, 8 ≤ dg G x W := by
    intro x hx
    have hq := nn_clq hx hα
    have : (nn G x W).card ≤ 7 := by
      by_contra h
      obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (s := nn G x W) (n := 8) (by omega)
      exact hK ⟨B, hB.trans (nn_subset x W), hBc, hq.mono hB⟩
    have := card_split (G := G) hx
    omega
  have hP := P_ge_of_dg hdg
  have hDW := hD W subset_rfl
  rw [hc, t8_16] at hDW
  rw [hc] at hP
  -- so every degree is exactly eight
  have hdg8 : ∀ x ∈ W, dg G x W = 8 := by
    intro x hx
    by_contra hne
    have hlt : ∑ _y ∈ W, 8 < ∑ y ∈ W, dg G y W :=
      Finset.sum_lt_sum hdg ⟨x, hx, by have := hdg x hx; omega⟩
    rw [Finset.sum_const, smul_eq_mul, hc, ← P_eq_sum] at hlt
    omega
  -- the complement
  have hreg : ∀ x ∈ W, dg Gᶜ x W = 7 := by
    intro x hx
    have := dg_add_dg_compl (G := G) hx
    rw [hdg8 x hx, hc] at this; omega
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
  have hαL : AlphaLe Gᶜ W 7 := by
    intro S hS hI
    rw [indep_compl_iff] at hI
    by_contra h
    obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (s := S) (n := 8) (by omega)
    exact hK ⟨B, hB.trans hS, hBc, hI.mono hB⟩
  have h9 : Low9 Gᶜ W := by
    intro S hS hSc
    have h1 := hA S hS hSc
    have h2 := P_add_P_compl (G := G) S
    rw [hSc] at h2
    omega
  obtain ⟨z, hz⟩ : W.Nonempty := Finset.card_pos.mp (by omega)
  exact no_regular16 hT hαL h9 hz hc hreg

/-- One ladder step: if no set of level `a` has `n` vertices, every vertex of a level-`a+1` set
misses fewer than `n` others. -/
lemma dg_ge_of_empty {a n : ℕ} (E : ∀ W : Finset V, Fam G a W → n ≤ W.card → False)
    {W : Finset V} (hW : Fam G (a + 1) W) : ∀ x ∈ W, W.card - n ≤ dg G x W := by
  intro x hx
  have h1 : (nn G x W).card < n := by
    by_contra h; exact E _ (fam_nn hW hx) (by omega)
  have := card_split (G := G) hx
  omega

theorem empty3 (W : Finset V) (hW : Fam G 3 W) (hc : 25 ≤ W.card) : False := by
  obtain ⟨W, -, hc, hW⟩ := hW.exists_card hc
  have hdg := dg_ge_of_empty (a := 2) (n := 16) empty2 hW
  rw [hc] at hdg
  have hP := P_ge_of_dg hdg
  have hDW := hW.2.1 W subset_rfl
  rw [hc, t8_25] at hDW
  rw [hc] at hP
  omega

theorem empty4 (W : Finset V) (hW : Fam G 4 W) (hc : 36 ≤ W.card) : False := by
  obtain ⟨W, -, hc, hW⟩ := hW.exists_card hc
  have hdg := dg_ge_of_empty (a := 3) (n := 25) empty3 hW
  rw [hc] at hdg
  have hP := P_ge_of_dg hdg
  have hDW := hW.2.1 W subset_rfl
  rw [hc, t8_36] at hDW
  rw [hc] at hP
  omega

end Erdos617.R8
