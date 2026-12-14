import Erdos617.Pairs

/-!
# Erdős Problem 617, r = 8: basic definitions

Nine-set caps, eight-cliques, complements and the minimum-degree accounting used by the
recursive edge floors. Edge counts are doubled, as in the r = 6 development.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617.R8

open Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- Every nine vertices of `W` span at most 29 edges. -/
def Cap9 (W : Finset V) : Prop := ∀ S ⊆ W, S.card = 9 → P G S ≤ 58

variable (G) in
/-- `W` contains a clique on eight vertices. -/
def HasK8 (W : Finset V) : Prop := ∃ B ⊆ W, B.card = 8 ∧ Clq G B

lemma Cap9.mono {W W' : Finset V} (h : Cap9 G W) (hW : W' ⊆ W) : Cap9 G W' :=
  fun S hS hc => h S (hS.trans hW) hc

lemma HasK8.mono {W W' : Finset V} (h : HasK8 G W') (hW : W' ⊆ W) : HasK8 G W := by
  obtain ⟨B, hB, hc, hq⟩ := h; exact ⟨B, hB.trans hW, hc, hq⟩

/-! ### Complements -/

lemma dg_add_dg_compl {v : V} {W : Finset V} (hv : v ∈ W) :
    dg G v W + dg Gᶜ v W + 1 = W.card := by
  unfold dg
  rw [← Finset.sum_add_distrib]
  have : ∀ w ∈ W, ((if G.Adj v w then 1 else 0) + (if Gᶜ.Adj v w then 1 else 0) : ℕ)
      = if v ≠ w then 1 else 0 := by
    intro w _
    by_cases hvw : v = w
    · subst hvw; simp
    · by_cases h : G.Adj v w <;> simp [SimpleGraph.compl_adj, hvw, h]
  rw [Finset.sum_congr rfl this, ← Finset.card_filter, Finset.filter_ne,
    Finset.card_erase_of_mem hv]
  have := Finset.card_pos.mpr ⟨v, hv⟩
  omega

lemma P_add_P_compl (W : Finset V) : P G W + P Gᶜ W = W.card * (W.card - 1) := by
  unfold P cr
  rw [← Finset.sum_add_distrib]
  calc ∑ x ∈ W, (dg G x W + dg Gᶜ x W) = ∑ _x ∈ W, (W.card - 1) := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have := dg_add_dg_compl (G := G) hx; omega
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

lemma indep_compl_iff {S : Finset V} : Indep Gᶜ S ↔ Clq G S := by
  constructor
  · intro h x hx y hy hxy
    by_contra hn
    exact h x hx y hy hxy ((SimpleGraph.compl_adj G x y).mpr ⟨hxy, hn⟩)
  · intro h x hx y hy hxy hadj
    exact ((SimpleGraph.compl_adj G x y).mp hadj).2 (h x hx y hy hxy)

lemma clq_compl_iff {S : Finset V} : Clq Gᶜ S ↔ Indep G S := by
  constructor
  · intro h x hx y hy hxy hadj
    exact ((SimpleGraph.compl_adj G x y).mp (h x hx y hy hxy)).2 hadj
  · intro h x hx y hy hxy
    exact (SimpleGraph.compl_adj G x y).mpr ⟨hxy, h x hx y hy hxy⟩

/-! ### Eight-cliques under a nine-set cap -/

/-- A vertex outside an eight-clique has at most one neighbour in it. -/
lemma Cap9.dg_clq8_le_one {W B : Finset V} (hA : Cap9 G W) (hBW : B ⊆ W) (hB : B.card = 8)
    (hq : Clq G B) {x : V} (hx : x ∈ W) (hxB : x ∉ B) : dg G x B ≤ 1 := by
  have h9 : (insert x B).card = 9 := by rw [Finset.card_insert_of_notMem hxB, hB]
  have := hA _ (Finset.insert_subset hx hBW) h9
  rw [P_insert hxB, P_of_clq hq, hB] at this
  omega

/-- A nine-vertex clique violates the cap. -/
lemma Cap9.not_clq9 {W S : Finset V} (hA : Cap9 G W) (hS : S ⊆ W) (hc : 9 ≤ S.card) :
    ¬ Clq G S := by
  intro hq
  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (s := S) (n := 9) hc
  have := hA T (hTS.trans hS) hTc
  rw [P_of_clq (hq.mono hTS), hTc] at this
  omega

/-- Removing an eight-clique lowers the independence number. -/
lemma peel8_alpha {W B : Finset V} {s : ℕ} (hA : Cap9 G W) (hα : AlphaLe G W (s + 1))
    (hs : s ≤ 6) (hBW : B ⊆ W) (hB : B.card = 8) (hq : Clq G B) : AlphaLe G (W \ B) s := by
  intro I hI hInd
  have hIW : I ⊆ W := hI.trans Finset.sdiff_subset
  have hIc : I.card ≤ s + 1 := hα I hIW hInd
  set T := I.biUnion (fun x => B.filter (G.Adj x)) with hT
  have hTc : T.card ≤ I.card := by
    calc T.card ≤ ∑ x ∈ I, (B.filter (G.Adj x)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ I, 1 := Finset.sum_le_sum (fun x hx => by
          rw [← dg_eq_card]
          exact hA.dg_clq8_le_one hBW hB hq (hIW hx) (Finset.mem_sdiff.mp (hI hx)).2)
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

lemma peel8_P {W B : Finset V} (hBW : B ⊆ W) (hB : B.card = 8) (hq : Clq G B) :
    P G (W \ B) + 56 ≤ P G W := by
  have := P_union (G := G) (Finset.disjoint_sdiff : Disjoint B (W \ B))
  rw [Finset.union_sdiff_of_subset hBW, P_of_clq hq, hB] at this
  omega

lemma peel8_card {W B : Finset V} (hBW : B ⊆ W) (hB : B.card = 8) :
    (W \ B).card + 8 = W.card := by
  have := Finset.card_sdiff_add_card_eq_card hBW
  omega

/-! ### Minimum-degree accounting -/

/-- The doubled upper bound on the edges inside the neighbourhood of a minimum-degree vertex. -/
def pnMax (d : ℕ) : ℕ := if d < 7 then d * (d - 1) else if d = 7 then 40 else 3 * d * (d - 1) / 4

/-- The doubled gain from deleting a closed neighbourhood of a minimum-degree vertex. -/
def gain (d : ℕ) : ℕ := 2 * (d * d) - pnMax d

/-- Some `q`-subset of `W` carries at least the average share of the edges. -/
lemma exists_subset_avg_ge (W : Finset V) (q : ℕ) (hq : q ≤ W.card) :
    ∃ S ⊆ W, S.card = q ∧
      (q * (q - 1) - P G S) * (W.card * (W.card - 1)) ≤
        (W.card * (W.card - 1) - P G W) * (q * (q - 1)) := by
  obtain ⟨S, hSW, hSc, hS⟩ := exists_subset_avg (G := Gᶜ) W q hq
  refine ⟨S, hSW, hSc, ?_⟩
  have h1 := P_add_P_compl (G := G) S
  have h2 := P_add_P_compl (G := G) W
  rw [hSc] at h1
  have e1 : q * (q - 1) - P G S = P Gᶜ S := by omega
  have e2 : W.card * (W.card - 1) - P G W = P Gᶜ W := by omega
  rw [e1, e2]; exact hS

lemma pn_le_pnMax {v : V} {W : Finset V} (hv : v ∈ W) (hA : Cap9 G W) (hK : ¬ HasK8 G W) :
    P G (nb G v W) ≤ pnMax (dg G v W) := by
  set d := dg G v W with hd
  have hNc : (nb G v W).card = d := card_nb v W
  have hle := P_le (G := G) (nb G v W)
  rw [hNc] at hle
  unfold pnMax
  split_ifs with h7 h7'
  · exact hle
  · -- `N` is not a clique, else `N ∪ {v}` is an eight-clique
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
  · -- average the cap over eight-subsets of `N`
    have h8 : 8 ≤ (nb G v W).card := by omega
    obtain ⟨S, hSN, hSc, hS⟩ := exists_subset_avg_ge (G := G) (nb G v W) 8 h8
    have hvS : v ∉ S := fun h => v_not_mem_nb v W (hSN h)
    have h9 : (insert v S).card = 9 := by rw [Finset.card_insert_of_notMem hvS, hSc]
    have hcap := hA _ (Finset.insert_subset hv ((hSN.trans (nb_subset v W)))) h9
    rw [P_insert hvS] at hcap
    have hdvS : dg G v S = 8 := by
      rw [dg_eq_card_of_clq (fun x hx => (mem_nb.mp (hSN hx)).2), hSc]
    rw [hdvS] at hcap
    rw [hNc] at hS
    have hPS : P G S ≤ 42 := by omega
    have h14 : 14 * (d * (d - 1)) ≤ (d * (d - 1) - P G (nb G v W)) * 56 := by
      have : 14 ≤ 8 * (8 - 1) - P G S := by omega
      calc 14 * (d * (d - 1)) ≤ (8 * (8 - 1) - P G S) * (d * (d - 1)) :=
            Nat.mul_le_mul_right _ this
        _ ≤ _ := hS
    have h4 : P G (nb G v W) * 4 ≤ 3 * (d * (d - 1)) := by
      generalize d * (d - 1) = X at *
      generalize P G (nb G v W) = pN at *
      omega
    have e3 : 3 * d * (d - 1) = 3 * (d * (d - 1)) := by ring
    rw [e3]
    omega

/-- The accounting step: `P(nn) + gain d ≤ P W` for a minimum-degree vertex. -/
lemma accounting8 {v : V} {W : Finset V} (hv : v ∈ W) (hmin : ∀ x ∈ W, dg G v W ≤ dg G x W)
    (hA : Cap9 G W) (hK : ¬ HasK8 G W) :
    P G (nn G v W) + gain (dg G v W) ≤ P G W := by
  have h1 := mindeg_sum (G := G) hv hmin
  have h2 := pn_le_pnMax (G := G) hv hA hK
  have h3 := P_le (G := G) (nb G v W)
  rw [card_nb] at h3
  rw [P_split (G := G) hv]
  unfold gain
  generalize dg G v W = d at *
  generalize P G (nb G v W) = pN at *
  omega

/-- Plain accounting for arbitrary graphs, with the gain `d(d+1)`. -/
lemma accounting0 {v : V} {W : Finset V} (hv : v ∈ W) (hmin : ∀ x ∈ W, dg G v W ≤ dg G x W) :
    P G (nn G v W) + dg G v W * (dg G v W + 1) ≤ P G W := by
  have := accounting (G := G) hv hmin
  have e : dg G v W * (dg G v W + 1) = 2 * dg G v W + dg G v W * (dg G v W - 1) := by
    rcases dg G v W with _ | d
    · simp
    · simp; ring
  omega

end Erdos617.R8
