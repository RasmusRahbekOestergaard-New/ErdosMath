import Erdos617.R8.Cover
import Erdos617.R8.Ladder
import Erdos617.Pairs

/-!
# Erdős Problem 617, r = 8: the 23-vertex floor

A 23-vertex set of the level-3 family spans at least 91 edges (doubled: 182). Sneiderman uses
the Kang–Pikhurko bound and a computer search here; this proof needs neither.

The minimum degree is seven (six would leave sixteen non-neighbours of independence number two,
which `empty2` excludes). Fix `v` of degree seven, `A` its neighbourhood and `B` its fifteen
non-neighbours; the complement `L` is triangle-free on `B` with at most fifty edges. Two
non-adjacent `a₀, a₁ ∈ A` exist (no `K₈`), and the edge budget forces them to dominate all but
an `L`-independent seven-set `I ⊆ B` with exactly eight neighbours between them. The cover
endgame then yields eight vertices of `B` spanning at least 26 colour edges, and the nine-set
cap at `a₀` and at `a₁` leaves too few edges to the seven of them outside `I`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617.R8

open Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma t8_15 : t8 15 = 14 := by decide
lemma t8_10 : t8 10 = 4 := by decide

lemma P_le_of_dg {W : Finset V} {d : ℕ} (h : ∀ x ∈ W, dg G x W ≤ d) : P G W ≤ W.card * d := by
  rw [P_eq_sum]
  calc ∑ x ∈ W, dg G x W ≤ ∑ _x ∈ W, d := Finset.sum_le_sum h
    _ = W.card * d := by rw [Finset.sum_const, smul_eq_mul]

lemma cover_sum {S : Finset V} {a b : V} (h : ∀ c ∈ S, G.Adj a c ∨ G.Adj b c) :
    S.card ≤ dg G a S + dg G b S := by
  unfold dg
  rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro c hc
  rcases h c hc with h1 | h1
  · rw [if_pos h1]; omega
  · rw [if_pos h1]; omega

/-- The complement of a set with independence number two, no `K₈` and the nine-set cap. -/
lemma compl_props {U : Finset V} (hA : Cap9 G U) (hα : AlphaLe G U 2) (hK : ¬ HasK8 G U) :
    TriFree Gᶜ U ∧ AlphaLe Gᶜ U 7 ∧ Low9 Gᶜ U ∧ ∀ x ∈ U, dg Gᶜ x U ≤ 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy w hw hxy hyw hxw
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
  · intro S hS hI
    rw [indep_compl_iff] at hI
    by_contra h
    obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (s := S) (n := 8) (by omega)
    exact hK ⟨B, hB.trans hS, hBc, hI.mono hB⟩
  · intro S hS hSc
    have h1 := hA S hS hSc
    have h2 := P_add_P_compl (G := G) S
    rw [hSc] at h2
    omega
  · intro x hx
    have hq := nn_clq hx hα
    have h8 : (nn G x U).card ≤ 7 := by
      by_contra h
      obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (s := nn G x U) (n := 8) (by omega)
      exact hK ⟨B, hB.trans (nn_subset x U), hBc, hq.mono hB⟩
    have := card_split (G := G) hx
    have := dg_add_dg_compl (G := G) hx
    omega

/-- Common non-neighbours of two non-adjacent vertices form a clique when `α ≤ 3`. -/
lemma clq_common_nonnbrs {W U : Finset V} {a a' : V} (hUW : U ⊆ W) (ha : a ∈ W) (ha' : a' ∈ W)
    (haU : a ∉ U) (ha'U : a' ∉ U) (hne : a ≠ a') (hnadj : ¬ G.Adj a a')
    (hα : AlphaLe G W 3) : Clq G (U.filter (fun u => ¬ G.Adj a u ∧ ¬ G.Adj a' u)) := by
  intro y hy z hz hyz
  by_contra hadj
  rw [Finset.mem_filter] at hy hz
  have hI : Indep G {a, a', y, z} := by
    intro p hp q hq hpq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hpq
      | exact hnadj
      | exact fun h => hnadj h.symm
      | exact hy.2.1 | exact hy.2.2 | exact hz.2.1 | exact hz.2.2
      | exact fun h => hy.2.1 h.symm | exact fun h => hy.2.2 h.symm
      | exact fun h => hz.2.1 h.symm | exact fun h => hz.2.2 h.symm
      | exact hadj | exact fun h => hadj h.symm
  have hsub : ({a, a', y, z} : Finset V) ⊆ W := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ha
    · exact ha'
    · exact hUW hy.1
    · exact hUW hz.1
  have := hα _ hsub hI
  have hay : a ≠ y := fun h => haU (h ▸ hy.1)
  have haz : a ≠ z := fun h => haU (h ▸ hz.1)
  have ha'y : a' ≠ y := fun h => ha'U (h ▸ hy.1)
  have ha'z : a' ≠ z := fun h => ha'U (h ▸ hz.1)
  rw [Finset.card_insert_of_notMem (by simp [hne, hay, haz]),
    Finset.card_insert_of_notMem (by simp [ha'y, ha'z]),
    Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton] at this
  omega

/-- **The 23-vertex floor**: `P₃(23) ≥ 91`. -/
theorem floor23 (W : Finset V) (hW : Fam G 3 W) (hc : W.card = 23) : 182 ≤ P G W := by
  by_contra hlt
  rw [not_le] at hlt
  have hmin7 := dg_ge_of_empty (a := 2) (n := 16) empty2 hW
  obtain ⟨hCap, hD, hα, hK⟩ := hW
  rw [hc] at hmin7
  have hmin : ∀ x ∈ W, 7 ≤ dg G x W := fun x hx => by have := hmin7 x hx; omega
  obtain ⟨v, hv, hdv⟩ : ∃ v ∈ W, dg G v W = 7 := by
    by_contra hno
    have h8 : ∀ x ∈ W, 8 ≤ dg G x W := fun x hx => by
      have := hmin x hx
      by_contra h
      exact hno ⟨x, hx, by omega⟩
    have := P_ge_of_dg h8
    omega
  have hsplit := card_split (G := G) hv
  have hBc : (nn G v W).card = 15 := by omega
  have hAc : (nb G v W).card = 7 := by rw [card_nb, hdv]
  have hBW := nn_subset (G := G) v W
  have hAW := nb_subset (G := G) v W
  have hαB : AlphaLe G (nn G v W) 2 := alpha_nn hv hα
  obtain ⟨hT, hαL, h9, hΔ⟩ := compl_props (hCap.mono hBW) hαB (fun h => hK (h.mono hBW))
  -- density on `B`
  have hDB := hD _ hBW
  rw [hBc, t8_15] at hDB
  have hcB := P_add_P_compl (G := G) (nn G v W)
  rw [hBc] at hcB
  -- the complement has at most fifty edges on `B`
  have hmL : P Gᶜ (nn G v W) ≤ 100 := by
    by_cases hz : ∃ z ∈ nn G v W, dg Gᶜ z (nn G v W) = 7
    · obtain ⟨z, hz, hdz⟩ := hz
      exact P_le_100_of_deg7 hT hαL h9 hz hdz hBc hΔ
    · have h6 : ∀ x ∈ nn G v W, dg Gᶜ x (nn G v W) ≤ 6 := fun x hx => by
        have := hΔ x hx
        by_contra h
        exact hz ⟨x, hx, by omega⟩
      have := P_le_of_dg h6
      omega
  -- two non-adjacent neighbours of `v`
  have hAnc : ¬ Clq G (nb G v W) := by
    intro hq
    apply hK
    refine ⟨insert v (nb G v W), Finset.insert_subset hv hAW, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (v_not_mem_nb v W), hAc]
    · exact clq_insert hq (fun x hx _ => (mem_nb.mp hx).2)
  obtain ⟨a0, ha0, a1, ha1, hne, hna⟩ := exists_nonadj_pair hAnc
  have ha0B : a0 ∉ nn G v W := fun h => Finset.disjoint_left.mp (disjoint_nb_nn v W) ha0 h
  have ha1B : a1 ∉ nn G v W := fun h => Finset.disjoint_left.mp (disjoint_nb_nn v W) ha1 h
  -- the edge budget
  have hPW := P_split (G := G) hv
  have hcA := P_add_P_compl (G := G) (nb G v W)
  rw [hAc] at hcA
  have hcr : cr G (nb G v W) (nn G v W) = dg G a0 (nn G v W) + dg G a1 (nn G v W) +
      ∑ x ∈ rest2 (nb G v W) a0 a1, dg G x (nn G v W) := by
    unfold cr; exact sum_rest2 ha0 ha1 hne _
  have hper : ∀ x ∈ nb G v W, dg Gᶜ x (nb G v W) ≤ dg G x (nn G v W) := by
    intro x hx
    have h1 := dg_split hv hx
    have h2 := dg_add_dg_compl (G := G) hx
    have h3 := hmin x (hAW hx)
    rw [hAc] at h2
    omega
  have hrest : ∑ x ∈ rest2 (nb G v W) a0 a1, dg Gᶜ x (nb G v W) ≤
      ∑ x ∈ rest2 (nb G v W) a0 a1, dg G x (nn G v W) :=
    Finset.sum_le_sum (fun x hx => hper x (rest2_subset _ _ _ hx))
  have hf2 : P Gᶜ (nb G v W) = dg Gᶜ a0 (nb G v W) + dg Gᶜ a1 (nb G v W) +
      ∑ x ∈ rest2 (nb G v W) a0 a1, dg Gᶜ x (nb G v W) := by
    rw [P_eq_sum]; exact sum_rest2 ha0 ha1 hne _
  have hadjM : Gᶜ.Adj a0 a1 := by rw [SimpleGraph.compl_adj]; exact ⟨hne, hna⟩
  have hPr := P_rest2 (G := Gᶜ) ha0 ha1 hne
  rw [if_pos hadjM] at hPr
  have hd0 := dg_rest2 (G := Gᶜ) (x := a0) ha0 ha1 hne
  rw [if_neg (Gᶜ.irrefl), if_pos hadjM] at hd0
  have hd1 := dg_rest2 (G := Gᶜ) (x := a1) ha0 ha1 hne
  rw [if_pos hadjM.symm, if_neg (Gᶜ.irrefl)] at hd1
  have hkey : 2 * (dg G a0 (nn G v W) + dg G a1 (nn G v W)) + 83 ≤ P Gᶜ (nn G v W) := by
    omega
  -- the common non-neighbours `T` of `a₀, a₁` in `B`
  have hTq := clq_common_nonnbrs hBW (hAW ha0) (hAW ha1) ha0B ha1B hne hna hα
  generalize hTdef : (nn G v W).filter (fun u => ¬ G.Adj a0 u ∧ ¬ G.Adj a1 u) = T at hTq
  have hTB : T ⊆ nn G v W := by rw [← hTdef]; exact Finset.filter_subset _ _
  have hT7 : T.card ≤ 7 := by
    by_contra h
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (s := T) (n := 8) (by omega)
    exact hK ⟨S, hS.trans (hTB.trans hBW), hSc, hTq.mono hS⟩
  have hCcov : ∀ c ∈ nn G v W \ T, G.Adj a0 c ∨ G.Adj a1 c := by
    intro c hc
    rw [Finset.mem_sdiff] at hc
    by_contra h
    rw [not_or] at h
    exact hc.2 (by rw [← hTdef, Finset.mem_filter]; exact ⟨hc.1, h⟩)
  have hdgC : ∀ a, (∀ u ∈ T, ¬ G.Adj a u) → dg G a (nn G v W) = dg G a (nn G v W \ T) := by
    intro a ha
    conv_lhs => rw [← Finset.sdiff_union_of_subset hTB]
    rw [dg_union Finset.sdiff_disjoint, dg_eq_zero_of ha]; ring
  have h0T : ∀ u ∈ T, ¬ G.Adj a0 u := fun u hu => by
    rw [← hTdef, Finset.mem_filter] at hu; exact hu.2.1
  have h1T : ∀ u ∈ T, ¬ G.Adj a1 u := fun u hu => by
    rw [← hTdef, Finset.mem_filter] at hu; exact hu.2.2
  rw [hdgC a0 h0T, hdgC a1 h1T] at hkey
  have hcov := cover_sum hCcov
  have hCc : (nn G v W \ T).card = 15 - T.card := by
    rw [Finset.card_sdiff_of_subset hTB, hBc]
  have hTc : T.card = 7 := by omega
  have hP100 : 100 ≤ P Gᶜ (nn G v W) := by
    obtain ⟨k, hk⟩ := P_even (G := Gᶜ) (nn G v W)
    omega
  have hCc8 : (nn G v W \ T).card = 8 := by omega
  -- the ten-set `{a₀, a₁} ∪ C`
  have hC10 : 10 ≤ P Gᶜ (nn G v W \ T) := by
    have hCB : nn G v W \ T ⊆ nn G v W := Finset.sdiff_subset
    have ha1C : a1 ∉ nn G v W \ T := fun h => ha1B (hCB h)
    have ha0C : a0 ∉ insert a1 (nn G v W \ T) := by
      rw [Finset.mem_insert, not_or]; exact ⟨hne, fun h => ha0B (hCB h)⟩
    have hsub : insert a0 (insert a1 (nn G v W \ T)) ⊆ W :=
      Finset.insert_subset (hAW ha0) (Finset.insert_subset (hAW ha1) (hCB.trans hBW))
    have hS := hD _ hsub
    rw [Finset.card_insert_of_notMem ha0C, Finset.card_insert_of_notMem ha1C, hCc8, t8_10,
      P_insert ha0C, P_insert ha1C, dg_insert_of_notMem ha1C, if_neg hna] at hS
    have := P_add_P_compl (G := G) (nn G v W \ T)
    rw [hCc8] at this
    omega
  have hTind : Indep Gᶜ T := indep_compl_iff.mpr hTq
  obtain ⟨w, hwT, R, hRC, hRc, hwR, hPR⟩ :=
    cover_end hT hαL h9 hTB hTind hTc hBc hP100 hC10
  -- the nine-set cap at `a₀` and `a₁`
  have hwB : w ∈ nn G v W := hTB hwT
  have hRB : R ⊆ nn G v W := hRC.trans Finset.sdiff_subset
  have hwRc : (insert w R).card = 8 := by rw [Finset.card_insert_of_notMem hwR, hRc]
  have hcap : ∀ a ∈ nb G v W, dg G a R ≤ 3 := by
    intro a ha
    have haB : a ∉ nn G v W := fun h => Finset.disjoint_left.mp (disjoint_nb_nn v W) ha h
    have haR : a ∉ insert w R := by
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h => haB (h ▸ hwB), fun h => haB (hRB h)⟩
    have hsub : insert a (insert w R) ⊆ W :=
      Finset.insert_subset (hAW ha) (Finset.insert_subset (hBW hwB) (hRB.trans hBW))
    have h9' := hCap _ hsub (by rw [Finset.card_insert_of_notMem haR, hwRc])
    rw [P_insert haR] at h9'
    have := P_add_P_compl (G := G) (insert w R)
    rw [hwRc] at this
    have := dg_mono (G := G) (v := a) (Finset.subset_insert w R)
    omega
  have hRcov := cover_sum (fun c hc => hCcov c (hRC hc))
  have := hcap a0 ha0
  have := hcap a1 ha1
  omega

end Erdos617.R8
