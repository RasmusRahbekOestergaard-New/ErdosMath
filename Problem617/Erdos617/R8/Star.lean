import Erdos617.R8.Defs

/-!
# Erdős Problem 617, r = 8: the star of a degree-seven vertex in a triangle-free graph

Here `L` is a triangle-free graph on `B` with independence number at most seven in which every
nine vertices span at least seven edges (in the application, `L` is the complement of the
target colour). For a vertex `z` of degree seven with neighbourhood `N` and non-neighbourhood
`Q`, write `p b` for the number of neighbours of `b ∈ Q` in `N`. Vertices with `p b ≥ 4` are
*high*, the others *low*. At most six vertices are high and at most two are low.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617.R8

open Erdos617

variable {V : Type*} [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]

variable (L) in
/-- Triangle-freeness on `B`. -/
def TriFree (B : Finset V) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ w ∈ B, L.Adj x y → L.Adj y w → L.Adj x w → False

variable (L) in
/-- Every nine vertices of `B` span at least seven edges. -/
def Low9 (B : Finset V) : Prop := ∀ S ⊆ B, S.card = 9 → 14 ≤ P L S

lemma dg_pos_of_adj' {b w : V} {S : Finset V} (hw : w ∈ S) (h : L.Adj b w) : 1 ≤ dg L b S := by
  rw [dg_eq_card]; exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, h⟩⟩

lemma dg_insert_of_notMem {b c : V} {S : Finset V} (hc : c ∉ S) :
    dg L b (insert c S) = dg L b S + (if L.Adj b c then 1 else 0) := by
  unfold dg; rw [Finset.sum_insert hc]; ring

section star

variable {B : Finset V} (hT : TriFree L B) (hα : AlphaLe L B 7) (h9 : Low9 L B)
  {z : V} (hz : z ∈ B) (hd : dg L z B = 7)

include hT hz in
lemma nb_indep : Indep L (nb L z B) := by
  intro x hx y hy hxy hadj
  rw [mem_nb] at hx hy
  exact hT z hz x hx.1 y hy.1 hx.2 hadj hy.2

include hd in
lemma card_nbz : (nb L z B).card = 7 := by rw [card_nb, hd]

lemma not_adj_of_mem_nn {b : V} (hb : b ∈ nn L z B) : ¬ L.Adj z b := (mem_nn.mp hb).2.2

include hT hz h9 hd in
/-- Two vertices of `Q` together with `N` form a nine-set. -/
lemma pair_bound {b c : V} (hb : b ∈ nn L z B) (hc : c ∈ nn L z B) (hbc : b ≠ c) :
    7 ≤ dg L b (nb L z B) + dg L c (nb L z B) + (if L.Adj b c then 1 else 0) := by
  have hbN : b ∉ nb L z B := fun h => Finset.disjoint_left.mp (disjoint_nb_nn z B) h hb
  have hcN : c ∉ nb L z B := fun h => Finset.disjoint_left.mp (disjoint_nb_nn z B) h hc
  have hbN' : b ∉ insert c (nb L z B) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hbc, hbN⟩
  have hS : insert b (insert c (nb L z B)) ⊆ B := by
    refine Finset.insert_subset (nn_subset z B hb) (Finset.insert_subset (nn_subset z B hc) ?_)
    exact nb_subset z B
  have hSc : (insert b (insert c (nb L z B))).card = 9 := by
    rw [Finset.card_insert_of_notMem hbN', Finset.card_insert_of_notMem hcN, card_nbz hd]
  have h := h9 _ hS hSc
  rw [P_insert hbN', P_insert hcN, P_of_indep (nb_indep hT hz)] at h
  rw [dg_insert_of_notMem hcN] at h
  omega


include hT in
/-- Two high vertices are not adjacent. -/
lemma high_nonadj {b c : V} (hb : b ∈ nn L z B) (hc : c ∈ nn L z B)
    (hpb : 4 ≤ dg L b (nb L z B)) (hpc : 4 ≤ dg L c (nb L z B)) (hdz : (nb L z B).card = 7) :
    ¬ L.Adj b c := by
  intro hbc
  rw [dg_eq_card] at hpb hpc
  have hlt : (nb L z B).card < ((nb L z B).filter (L.Adj b)).card +
      ((nb L z B).filter (L.Adj c)).card := by omega
  obtain ⟨w, hw⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) hlt
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hw
  have hwB : w ∈ B := nb_subset z B hw.1.1
  exact hT b (nn_subset z B hb) c (nn_subset z B hc) w hwB hbc hw.2.2 hw.1.2

/-- The high vertices. -/
def highs (L : SimpleGraph V) [DecidableRel L.Adj] (z : V) (B : Finset V) : Finset V :=
  (nn L z B).filter (fun b => 4 ≤ dg L b (nb L z B))

/-- The low vertices. -/
def lows (L : SimpleGraph V) [DecidableRel L.Adj] (z : V) (B : Finset V) : Finset V :=
  (nn L z B).filter (fun b => ¬ 4 ≤ dg L b (nb L z B))

lemma card_highs_add_lows : (highs L z B).card + (lows L z B).card = (nn L z B).card :=
  Finset.card_filter_add_card_filter_not _

include hT hα hz hd in
lemma card_highs_le : (highs L z B).card ≤ 6 := by
  have hzH : z ∉ highs L z B := fun h => v_not_mem_nn z B (Finset.mem_filter.mp h).1
  have hI : Indep L (insert z (highs L z B)) := by
    refine indep_insert ?_ ?_
    · intro b hb c hc hbc
      rw [highs, Finset.mem_filter] at hb hc
      exact high_nonadj hT hb.1 hc.1 hb.2 hc.2 (card_nbz hd)
    · intro b hb
      exact not_adj_of_mem_nn (Finset.mem_filter.mp hb).1
  have hsub : insert z (highs L z B) ⊆ B :=
    Finset.insert_subset hz ((Finset.filter_subset _ _).trans (nn_subset z B))
  have := hα _ hsub hI
  rw [Finset.card_insert_of_notMem hzH] at this
  omega

include hT hz h9 hd in
/-- Two distinct low vertices are adjacent and both have exactly three neighbours in `N`. -/
lemma lows_pair {b c : V} (hb : b ∈ lows L z B) (hc : c ∈ lows L z B) (hbc : b ≠ c) :
    L.Adj b c ∧ dg L b (nb L z B) = 3 ∧ dg L c (nb L z B) = 3 := by
  rw [lows, Finset.mem_filter] at hb hc
  have := pair_bound hT h9 hz hd hb.1 hc.1 hbc
  by_cases hadj : L.Adj b c
  · rw [if_pos hadj] at this; exact ⟨hadj, by omega, by omega⟩
  · rw [if_neg hadj] at this; omega

include hT hz h9 hd in
lemma card_lows_le : (lows L z B).card ≤ 2 := by
  by_contra h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (show 2 < (lows L z B).card by omega)
  have h1 := (lows_pair hT h9 hz hd ha hb hab).1
  have h2 := (lows_pair hT h9 hz hd hb hc hbc).1
  have h3 := (lows_pair hT h9 hz hd ha hc hac).1
  have hB : ∀ x ∈ lows L z B, x ∈ B := fun x hx => nn_subset z B (Finset.mem_filter.mp hx).1
  exact hT a (hB a ha) b (hB b hb) c (hB c hc) h1 h2 h3

include hT hα hz h9 hd in
/-- The non-neighbourhood of a degree-seven vertex has at most eight vertices. -/
lemma card_nn_le_eight : (nn L z B).card ≤ 8 := by
  have := card_highs_add_lows (L := L) (z := z) (B := B)
  have := card_highs_le hT hα hz hd
  have := card_lows_le hT h9 hz hd
  omega

include hT hz in
/-- Adjacent vertices have disjoint neighbourhoods in `N`. -/
lemma dg_add_le_of_adj {b c : V} (hb : b ∈ B) (hc : c ∈ B) (hbc : L.Adj b c) :
    dg L b (nb L z B) + dg L c (nb L z B) ≤ (nb L z B).card := by
  rw [dg_eq_card, dg_eq_card, ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_filter] at hw1 hw2
    exact hT b hb c hc w (nb_subset z B hw1.1) hbc hw2.2 hw1.2

include hT hα h9 hz in
/-- **The sixteen-vertex case.** A triangle-free 7-regular graph on 16 vertices with
independence number at most seven, in which every nine vertices span at least seven edges,
does not exist. -/
lemma no_regular16 (hB : B.card = 16) (hreg : ∀ x ∈ B, dg L x B = 7) : False := by
  have hd := hreg z hz
  have hsplit := card_split (G := L) hz
  have hQ : (nn L z B).card = 8 := by omega
  have hNc := card_nbz hd
  have hsum := card_highs_add_lows (L := L) (z := z) (B := B)
  have hH := card_highs_le hT hα hz hd
  have hLo := card_lows_le hT h9 hz hd
  have hHc : (highs L z B).card = 6 := by omega
  have hLoc : (lows L z B).card = 2 := by omega
  obtain ⟨x, y, hxy, hxyL⟩ := Finset.card_eq_two.mp hLoc
  have hxL : x ∈ lows L z B := by rw [hxyL]; simp
  have hyL : y ∈ lows L z B := by rw [hxyL]; simp
  obtain ⟨hadj, hpx, hpy⟩ := lows_pair hT h9 hz hd hxL hyL hxy
  have hxB : x ∈ B := nn_subset z B (Finset.mem_filter.mp hxL).1
  have hyB : y ∈ B := nn_subset z B (Finset.mem_filter.mp hyL).1
  have hHB : ∀ r ∈ highs L z B, r ∈ B := fun r hr => nn_subset z B (Finset.mem_filter.mp hr).1
  -- Q splits into highs and lows
  have hQsplit : nn L z B = highs L z B ∪ lows L z B := by
    rw [highs, lows, Finset.filter_union_filter_not_eq]
  have hdisj : Disjoint (highs L z B) (lows L z B) := by
    rw [highs, lows]; exact Finset.disjoint_filter_filter_not _ _ _
  -- the highs are independent
  have hHind : Indep L (highs L z B) := by
    intro b hb c hc hbc
    rw [highs, Finset.mem_filter] at hb hc
    exact high_nonadj hT hb.1 hc.1 hb.2 hc.2 hNc
  -- the nine-set `{z} ∪ Q` gives `P Q ≥ 14`
  have hzQ : z ∉ nn L z B := v_not_mem_nn z B
  have h9Q := h9 (insert z (nn L z B)) (Finset.insert_subset hz (nn_subset z B))
    (by rw [Finset.card_insert_of_notMem hzQ, hQ])
  rw [P_insert hzQ, dg_eq_zero_of (fun b hb => not_adj_of_mem_nn hb)] at h9Q
  -- P Q = 2 + 2 s
  set s := dg L x (highs L z B) + dg L y (highs L z B) with hs
  have hPQ : P L (nn L z B) = 2 + 2 * s := by
    rw [hQsplit, P_union hdisj, P_of_indep hHind, hxyL, cr_symm]
    have hPxy : P L ({x, y} : Finset V) = 2 := by
      rw [show ({x, y} : Finset V) = insert x {y} from rfl, P_insert (by simpa using hxy),
        P_singleton, dg_singleton, if_pos hadj]
    have hcr : cr L ({x, y} : Finset V) (highs L z B) = s := by
      unfold cr; rw [Finset.sum_pair hxy]
    rw [hPxy, hcr]
  have hs6 : 6 ≤ s := by omega
  -- each high meets at most one of x, y, and then has at most four neighbours in N
  have hhigh : ∀ r ∈ highs L z B, dg L r (nb L z B) + 3 * ((if L.Adj x r then 1 else 0) +
      (if L.Adj y r then 1 else 0)) ≤ 7 := by
    intro r hr
    have hrB := hHB r hr
    have hpr : dg L r (nb L z B) ≤ 7 := by rw [← hNc]; exact dg_le_card _ _
    by_cases hxr : L.Adj x r
    · have hyr : ¬ L.Adj y r := fun hyr => hT x hxB y hyB r hrB hadj hyr hxr
      have := dg_add_le_of_adj hT hz hxB hrB hxr
      rw [if_pos hxr, if_neg hyr]; omega
    · by_cases hyr : L.Adj y r
      · have := dg_add_le_of_adj hT hz hyB hrB hyr
        rw [if_neg hxr, if_pos hyr]; omega
      · rw [if_neg hxr, if_neg hyr]; omega
  have hHsum : ∑ r ∈ highs L z B, dg L r (nb L z B) + 3 * s ≤ 42 := by
    have := Finset.sum_le_sum hhigh
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at this
    simp only [Finset.sum_const, hHc, smul_eq_mul] at this
    have e : ∑ r ∈ highs L z B, (if L.Adj x r then 1 else 0) +
        ∑ r ∈ highs L z B, (if L.Adj y r then 1 else 0) = s := rfl
    omega
  -- the edges between N and Q, counted from N
  have hcrN : cr L (nb L z B) (nn L z B) = 42 := by
    unfold cr
    have : ∀ w ∈ nb L z B, dg L w (nn L z B) = 6 := by
      intro w hw
      have h1 := dg_split (G := L) hz hw
      have h2 : dg L w (nb L z B) = 0 :=
        dg_eq_zero_of (fun u hu => by
          by_cases hwu : w = u
          · subst hwu; exact L.irrefl
          · exact nb_indep hT hz w hw u hu hwu)
      have h3 := hreg w (nb_subset z B hw)
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hNc]
  -- and counted from Q
  have hcrQ : cr L (nn L z B) (nb L z B) ≤ 30 := by
    rw [hQsplit, cr_union_left hdisj, hxyL]
    unfold cr
    rw [Finset.sum_pair hxy, hpx, hpy]
    omega
  rw [cr_symm] at hcrN
  omega

include hT hα h9 hz hd in
/-- **Fifteen vertices.** If every degree is at most seven and some vertex has degree seven,
the graph has at most 50 edges. -/
lemma P_le_100_of_deg7 (hB : B.card = 15) (hΔ : ∀ x ∈ B, dg L x B ≤ 7) : P L B ≤ 100 := by
  have hsplit := card_split (G := L) hz
  have hQ : (nn L z B).card = 7 := by omega
  have hNc := card_nbz hd
  have hsum := card_highs_add_lows (L := L) (z := z) (B := B)
  have hH := card_highs_le hT hα hz hd
  have hLo := card_lows_le hT h9 hz hd
  have hHB : ∀ r ∈ highs L z B, r ∈ B := fun r hr => nn_subset z B (Finset.mem_filter.mp hr).1
  have hQsplit : nn L z B = highs L z B ∪ lows L z B := by
    rw [highs, lows, Finset.filter_union_filter_not_eq]
  have hdisj : Disjoint (highs L z B) (lows L z B) := by
    rw [highs, lows]; exact Finset.disjoint_filter_filter_not _ _ _
  have hHind : Indep L (highs L z B) := by
    intro b hb c hc hbc
    rw [highs, Finset.mem_filter] at hb hc
    exact high_nonadj hT hb.1 hc.1 hb.2 hc.2 hNc
  have hPB : P L B = P L (nn L z B) + 2 * cr L (nn L z B) (nb L z B) + 14 := by
    rw [P_split (G := L) hz, P_of_indep (nb_indep hT hz), hd, cr_symm]; ring
  have hpN : ∀ b, dg L b (nb L z B) ≤ 7 := fun b => by rw [← hNc]; exact dg_le_card _ _
  rcases (show (lows L z B).card = 1 ∨ (lows L z B).card = 2 by omega) with h1 | h2
  · -- one low vertex `x` and six highs
    obtain ⟨x, hxL⟩ := Finset.card_eq_one.mp h1
    have hxL' : x ∈ lows L z B := by rw [hxL]; simp
    have hxQ : x ∈ nn L z B := (Finset.mem_filter.mp hxL').1
    have hxB : x ∈ B := nn_subset z B hxQ
    have hHc : (highs L z B).card = 6 := by omega
    set s := dg L x (highs L z B) with hs
    set px := dg L x (nb L z B) with hpx
    have hPQ : P L (nn L z B) = 2 * s := by
      rw [hQsplit, hxL, P_union (by rw [← hxL]; exact hdisj), P_of_indep hHind, P_singleton,
        cr_symm, cr_singleton_left]; ring
    have hcrQ : cr L (nn L z B) (nb L z B) = ∑ r ∈ highs L z B, dg L r (nb L z B) + px := by
      rw [hQsplit, hxL, cr_union_left (by rw [← hxL]; exact hdisj), cr_singleton_left]
      rfl
    have hhigh : ∀ r ∈ highs L z B,
        dg L r (nb L z B) + px * (if L.Adj x r then 1 else 0) ≤ 7 := by
      intro r hr
      by_cases hxr : L.Adj x r
      · have := dg_add_le_of_adj hT hz hxB (hHB r hr) hxr
        rw [if_pos hxr]; omega
      · rw [if_neg hxr]; have := hpN r; omega
    have hHsum : ∑ r ∈ highs L z B, dg L r (nb L z B) + px * s ≤ 42 := by
      have := Finset.sum_le_sum hhigh
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
      simp only [Finset.sum_const, hHc, smul_eq_mul] at this
      exact this
    -- `x` has a neighbour in `N`, else `N ∪ {x}` is independent
    have hpx1 : 1 ≤ px := by
      by_contra h0
      have h0' : px = 0 := by omega
      have hxN : x ∉ nb L z B := fun h => Finset.disjoint_left.mp (disjoint_nb_nn z B) h hxQ
      have hI : Indep L (insert x (nb L z B)) := by
        refine indep_insert (nb_indep hT hz) (fun w hw hadj => ?_)
        have := dg_pos_of_adj' hw hadj
        omega
      have := hα _ (Finset.insert_subset hxB (nb_subset z B)) hI
      rw [Finset.card_insert_of_notMem hxN, hNc] at this; omega
    -- `x` has a high neighbour, else `{z, x} ∪ highs` is independent
    have hs1 : 1 ≤ s := by
      by_contra h0
      have h0' : s = 0 := by omega
      have hxH : x ∉ highs L z B := fun h => Finset.disjoint_left.mp hdisj h hxL'
      have hzxH : z ∉ insert x (highs L z B) := by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => by subst h; exact v_not_mem_nn _ B hxQ,
          fun h => v_not_mem_nn z B (Finset.mem_filter.mp h).1⟩
      have hI : Indep L (insert z (insert x (highs L z B))) := by
        refine indep_insert (indep_insert hHind (fun w hw hadj => ?_)) (fun w hw => ?_)
        · have := dg_pos_of_adj' hw hadj; omega
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact not_adj_of_mem_nn hxQ
          · exact not_adj_of_mem_nn (Finset.mem_filter.mp hw).1
      have hsub : insert z (insert x (highs L z B)) ⊆ B :=
        Finset.insert_subset hz (Finset.insert_subset hxB (fun r hr => hHB r hr))
      have := hα _ hsub hI
      rw [Finset.card_insert_of_notMem hzxH, Finset.card_insert_of_notMem hxH, hHc] at this
      omega
    have hkey : s + px ≤ 1 + px * s := by
      obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      obtain ⟨p', hp'⟩ : ∃ p', px = p' + 1 := ⟨px - 1, by omega⟩
      rw [hs', hp']; nlinarith [Nat.zero_le (p' * s')]
    rw [hPB, hPQ, hcrQ]
    omega
  · -- two adjacent low vertices and five highs
    obtain ⟨x, y, hxy, hxyL⟩ := Finset.card_eq_two.mp h2
    have hxL : x ∈ lows L z B := by rw [hxyL]; simp
    have hyL : y ∈ lows L z B := by rw [hxyL]; simp
    obtain ⟨hadj, hpx, hpy⟩ := lows_pair hT h9 hz hd hxL hyL hxy
    have hxB : x ∈ B := nn_subset z B (Finset.mem_filter.mp hxL).1
    have hyB : y ∈ B := nn_subset z B (Finset.mem_filter.mp hyL).1
    have hHc : (highs L z B).card = 5 := by omega
    set s := dg L x (highs L z B) + dg L y (highs L z B) with hs
    have hPQ : P L (nn L z B) = 2 + 2 * s := by
      rw [hQsplit, P_union hdisj, P_of_indep hHind, hxyL, cr_symm]
      have hPxy : P L ({x, y} : Finset V) = 2 := by
        rw [show ({x, y} : Finset V) = insert x {y} from rfl, P_insert (by simpa using hxy),
          P_singleton, dg_singleton, if_pos hadj]
      have hcr : cr L ({x, y} : Finset V) (highs L z B) = s := by
        unfold cr; rw [Finset.sum_pair hxy]
      rw [hPxy, hcr]
    have hhigh : ∀ r ∈ highs L z B, dg L r (nb L z B) + 3 * ((if L.Adj x r then 1 else 0) +
        (if L.Adj y r then 1 else 0)) ≤ 7 := by
      intro r hr
      have hrB := hHB r hr
      have hpr := hpN r
      by_cases hxr : L.Adj x r
      · have hyr : ¬ L.Adj y r := fun hyr => hT x hxB y hyB r hrB hadj hyr hxr
        have := dg_add_le_of_adj hT hz hxB hrB hxr
        rw [if_pos hxr, if_neg hyr]; omega
      · by_cases hyr : L.Adj y r
        · have := dg_add_le_of_adj hT hz hyB hrB hyr
          rw [if_neg hxr, if_pos hyr]; omega
        · rw [if_neg hxr, if_neg hyr]; omega
    have hHsum : ∑ r ∈ highs L z B, dg L r (nb L z B) + 3 * s ≤ 35 := by
      have := Finset.sum_le_sum hhigh
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at this
      simp only [Finset.sum_const, hHc, smul_eq_mul] at this
      have e : ∑ r ∈ highs L z B, (if L.Adj x r then 1 else 0) +
          ∑ r ∈ highs L z B, (if L.Adj y r then 1 else 0) = s := rfl
      omega
    have hcrQ : cr L (nn L z B) (nb L z B) = 6 + ∑ r ∈ highs L z B, dg L r (nb L z B) := by
      rw [hQsplit, cr_union_left hdisj, hxyL]
      unfold cr
      rw [Finset.sum_pair hxy, hpx, hpy]; ring
    rw [hPB, hPQ, hcrQ]
    omega

end star

end Erdos617.R8
