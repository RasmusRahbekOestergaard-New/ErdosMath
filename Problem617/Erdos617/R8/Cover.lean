import Erdos617.R8.Star

/-!
# Erdős Problem 617, r = 8: the cover endgame

`L` is triangle-free on `B` (fifteen vertices), has independence number at most seven, and
every nine vertices span at least seven edges. Let `I ⊆ B` be an independent seven-set and
`C = B \ I`. For `c ∈ C` write `q c` for the number of neighbours of `c` in `I`; `c` is *high*
if `q c ≥ 4` and *low* otherwise. If `L` has at least 50 edges on `B` and at least five on `C`,
there is exactly one low vertex `ℓ`, it has a single neighbour `w₀` in `I`, and `w₀` has at most
two neighbours among the seven high vertices.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617.R8

open Erdos617

variable {V : Type*} [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj]

/-- Adjacent vertices of a triangle-free graph have disjoint neighbourhoods. -/
lemma dg_add_le_of_adj_on {B S : Finset V} (hT : TriFree L B) (hS : S ⊆ B) {b c : V}
    (hb : b ∈ B) (hc : c ∈ B) (hbc : L.Adj b c) : dg L b S + dg L c S ≤ S.card := by
  rw [dg_eq_card, dg_eq_card, ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_filter] at hw1 hw2
    exact hT b hb c hc w (hS hw1.1) hbc hw2.2 hw1.2

/-- High vertices outside `I`. -/
def hiI (L : SimpleGraph V) [DecidableRel L.Adj] (B I : Finset V) : Finset V :=
  (B \ I).filter (fun b => 4 ≤ dg L b I)

/-- Low vertices outside `I`. -/
def loI (L : SimpleGraph V) [DecidableRel L.Adj] (B I : Finset V) : Finset V :=
  (B \ I).filter (fun b => ¬ 4 ≤ dg L b I)

section cover

variable {B I : Finset V} (hT : TriFree L B) (hα : AlphaLe L B 7) (h9 : Low9 L B)
  (hIB : I ⊆ B) (hI : Indep L I) (hIc : I.card = 7)

include hα hIB hI hIc in
lemma one_le_dg_I {b : V} (hb : b ∈ B \ I) : 1 ≤ dg L b I := by
  by_contra h0
  rw [Finset.mem_sdiff] at hb
  have hI' : Indep L (insert b I) :=
    indep_insert hI (fun w hw hadj => by have := dg_pos_of_adj' hw hadj; omega)
  have := hα _ (Finset.insert_subset hb.1 hIB) hI'
  rw [Finset.card_insert_of_notMem hb.2, hIc] at this
  omega

include h9 hIB hI hIc in
lemma pair_bound_I {b c : V} (hb : b ∈ B \ I) (hc : c ∈ B \ I) (hbc : b ≠ c) :
    7 ≤ dg L b I + dg L c I + (if L.Adj b c then 1 else 0) := by
  rw [Finset.mem_sdiff] at hb hc
  have hbN' : b ∉ insert c I := by
    rw [Finset.mem_insert, not_or]; exact ⟨hbc, hb.2⟩
  have hS : insert b (insert c I) ⊆ B :=
    Finset.insert_subset hb.1 (Finset.insert_subset hc.1 hIB)
  have hSc : (insert b (insert c I)).card = 9 := by
    rw [Finset.card_insert_of_notMem hbN', Finset.card_insert_of_notMem hc.2, hIc]
  have h := h9 _ hS hSc
  rw [P_insert hbN', P_insert hc.2, P_of_indep hI, dg_insert_of_notMem hc.2] at h
  omega

include hT hIB hIc in
lemma hiI_indep : Indep L (hiI L B I) := by
  intro b hb c hc hbc hadj
  rw [hiI, Finset.mem_filter, Finset.mem_sdiff] at hb hc
  have := dg_add_le_of_adj_on hT hIB hb.1.1 hc.1.1 hadj
  omega

include hT h9 hIB hI hIc in
lemma loI_pair {b c : V} (hb : b ∈ loI L B I) (hc : c ∈ loI L B I) (hbc : b ≠ c) :
    L.Adj b c ∧ dg L b I = 3 ∧ dg L c I = 3 := by
  rw [loI, Finset.mem_filter] at hb hc
  have := pair_bound_I h9 hIB hI hIc hb.1 hc.1 hbc
  by_cases hadj : L.Adj b c
  · rw [if_pos hadj] at this; exact ⟨hadj, by omega, by omega⟩
  · rw [if_neg hadj] at this; omega

include hT h9 hIB hI hIc in
lemma card_loI_le : (loI L B I).card ≤ 2 := by
  by_contra h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card.mp (show 2 < (loI L B I).card by omega)
  have h1 := (loI_pair hT h9 hIB hI hIc ha hb hab).1
  have h2 := (loI_pair hT h9 hIB hI hIc hb hc hbc).1
  have h3 := (loI_pair hT h9 hIB hI hIc ha hc hac).1
  have hB : ∀ x ∈ loI L B I, x ∈ B := fun x hx =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
  exact hT a (hB a ha) b (hB b hb) c (hB c hc) h1 h2 h3

include hT hα h9 hIB hI hIc in
/-- **Cover endgame.** -/
theorem cover_end (hB : B.card = 15) (hP : 100 ≤ P L B) (hC : 10 ≤ P L (B \ I)) :
    ∃ w ∈ I, ∃ R ⊆ B \ I, R.card = 7 ∧ w ∉ R ∧ P L (insert w R) ≤ 4 := by
  have hCc : (B \ I).card = 8 := by rw [Finset.card_sdiff_of_subset hIB]; omega
  have hPB : P L B = P L (B \ I) + 2 * cr L (B \ I) I := by
    conv_lhs => rw [← Finset.union_sdiff_of_subset hIB]
    rw [P_union Finset.disjoint_sdiff, P_of_indep hI, cr_symm]; ring
  have hsum : (hiI L B I).card + (loI L B I).card = (B \ I).card :=
    Finset.card_filter_add_card_filter_not _
  have hLo := card_loI_le hT h9 hIB hI hIc
  have hCsplit : B \ I = hiI L B I ∪ loI L B I := by
    rw [hiI, loI, Finset.filter_union_filter_not_eq]
  have hdisj : Disjoint (hiI L B I) (loI L B I) := by
    rw [hiI, loI]; exact Finset.disjoint_filter_filter_not _ _ _
  have hHind := hiI_indep hT hIB hIc
  have hHC : hiI L B I ⊆ B \ I := Finset.filter_subset _ _
  have hHB : hiI L B I ⊆ B := hHC.trans Finset.sdiff_subset
  have hHI : ∀ r ∈ hiI L B I, dg L r I ≤ 7 := fun r _ => by rw [← hIc]; exact dg_le_card _ _
  rcases (show (loI L B I).card = 0 ∨ (loI L B I).card = 1 ∨ (loI L B I).card = 2 by omega)
    with h0 | h1 | h2
  · -- no low vertex: `C` is independent
    exfalso
    rw [Finset.card_eq_zero] at h0
    rw [hCsplit, h0, Finset.union_empty, P_of_indep hHind] at hC
    omega
  · -- one low vertex
    obtain ⟨x, hxL⟩ := Finset.card_eq_one.mp h1
    have hxL' : x ∈ loI L B I := by rw [hxL]; simp
    have hxC : x ∈ B \ I := (Finset.mem_filter.mp hxL').1
    have hxB : x ∈ B := (Finset.mem_sdiff.mp hxC).1
    have hHc : (hiI L B I).card = 7 := by omega
    have hq1 := one_le_dg_I hα hIB hI hIc hxC
    generalize hs : dg L x (hiI L B I) = s
    generalize hq : dg L x I = q at hq1
    have hPC : P L (B \ I) = 2 * s := by
      rw [hCsplit, hxL, P_union (by rw [← hxL]; exact hdisj), P_of_indep hHind, P_singleton,
        cr_symm, cr_singleton_left, hs]; ring
    have hcr : cr L (B \ I) I = ∑ r ∈ hiI L B I, dg L r I + q := by
      rw [hCsplit, hxL, cr_union_left (by rw [← hxL]; exact hdisj), cr_singleton_left, hq]
      rfl
    have hhigh : ∀ r ∈ hiI L B I, dg L r I + q * (if L.Adj x r then 1 else 0) ≤ 7 := by
      intro r hr
      by_cases hxr : L.Adj x r
      · have := dg_add_le_of_adj_on hT hIB hxB (hHB hr) hxr
        rw [if_pos hxr]; omega
      · rw [if_neg hxr]; have := hHI r hr; omega
    have hHsum : ∑ r ∈ hiI L B I, dg L r I + q * s ≤ 49 := by
      have := Finset.sum_le_sum hhigh
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
      simp only [Finset.sum_const, hHc, smul_eq_mul] at this
      rw [← hs]; exact this
    have hs5 : 5 ≤ s := by omega
    have hq1' : q = 1 := by
      by_contra hne
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 5 := ⟨s - 5, by omega⟩
      rw [hPB, hPC, hcr] at hP
      nlinarith [Nat.zero_le (q' * s')]
    -- the single neighbour `w` of `x` in `I`
    have hcardf : (I.filter (L.Adj x)).card = 1 := by rw [← dg_eq_card, hq, hq1']
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcardf
    have hwf : w ∈ I.filter (L.Adj x) := by rw [hw]; simp
    rw [Finset.mem_filter] at hwf
    have hwB : w ∈ B := hIB hwf.1
    have hwH : w ∉ hiI L B I := fun h => (Finset.mem_sdiff.mp (hHC h)).2 hwf.1
    have hdisj2 := dg_add_le_of_adj_on hT hHB hxB hwB hwf.2
    refine ⟨w, hwf.1, hiI L B I, hHC, hHc, hwH, ?_⟩
    rw [P_insert hwH, P_of_indep hHind]
    omega
  · -- two adjacent low vertices with three neighbours each in `I`
    exfalso
    obtain ⟨x, y, hxy, hxyL⟩ := Finset.card_eq_two.mp h2
    have hxL : x ∈ loI L B I := by rw [hxyL]; simp
    have hyL : y ∈ loI L B I := by rw [hxyL]; simp
    obtain ⟨hadj, hpx, hpy⟩ := loI_pair hT h9 hIB hI hIc hxL hyL hxy
    have hxB : x ∈ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxL).1).1
    have hyB : y ∈ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyL).1).1
    have hHc : (hiI L B I).card = 6 := by omega
    generalize hs : dg L x (hiI L B I) + dg L y (hiI L B I) = s
    have hPC : P L (B \ I) = 2 + 2 * s := by
      rw [hCsplit, P_union hdisj, P_of_indep hHind, hxyL, cr_symm]
      have hPxy : P L ({x, y} : Finset V) = 2 := by
        rw [show ({x, y} : Finset V) = insert x {y} from rfl, P_insert (by simpa using hxy),
          P_singleton, dg_singleton, if_pos hadj]
      have hcr : cr L ({x, y} : Finset V) (hiI L B I) = s := by
        unfold cr; rw [Finset.sum_pair hxy, hs]
      rw [hPxy, hcr]
    have hhigh : ∀ r ∈ hiI L B I, dg L r I + 3 * ((if L.Adj x r then 1 else 0) +
        (if L.Adj y r then 1 else 0)) ≤ 7 := by
      intro r hr
      have hrB := hHB hr
      have hpr := hHI r hr
      by_cases hxr : L.Adj x r
      · have hyr : ¬ L.Adj y r := fun hyr => hT x hxB y hyB r hrB hadj hyr hxr
        have := dg_add_le_of_adj_on hT hIB hxB hrB hxr
        rw [if_pos hxr, if_neg hyr]; omega
      · by_cases hyr : L.Adj y r
        · have := dg_add_le_of_adj_on hT hIB hyB hrB hyr
          rw [if_neg hxr, if_pos hyr]; omega
        · rw [if_neg hxr, if_neg hyr]; omega
    have hHsum : ∑ r ∈ hiI L B I, dg L r I + 3 * s ≤ 42 := by
      have := Finset.sum_le_sum hhigh
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at this
      simp only [Finset.sum_const, hHc, smul_eq_mul] at this
      have e : ∑ r ∈ hiI L B I, (if L.Adj x r then 1 else 0) +
          ∑ r ∈ hiI L B I, (if L.Adj y r then 1 else 0) = s := hs
      omega
    have hcr : cr L (B \ I) I = 6 + ∑ r ∈ hiI L B I, dg L r I := by
      rw [hCsplit, cr_union_left hdisj, hxyL]
      unfold cr
      rw [Finset.sum_pair hxy, hpx, hpy]; ring
    rw [hPB, hPC, hcr] at hP
    omega

end cover

end Erdos617.R8
