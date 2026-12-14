import Erdos617.Tools

/-!
# Erdős Problem 617, r = 6: pair decompositions and the small lemmas

* `terminal`: the terminal-complement lemma (Sneiderman, Lemma 2.7), in the colour graph.
* `P_ge_58`: an eleven-vertex set with independence number two and no `K6` spans at least 29
  edges. This replaces the appeal to Brouwer's (Kang–Pikhurko's) bound in the 18-vertex lemma.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Splitting off two vertices -/

/-- The set `N` without `p` and `q`. -/
def rest2 (N : Finset V) (p q : V) : Finset V := (N.erase p).erase q

lemma rest2_eq {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    N = insert p (insert q (rest2 N p q)) := by
  unfold rest2
  rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩), Finset.insert_erase hp]

lemma p_not_mem_rest2 (N : Finset V) (p q : V) : p ∉ rest2 N p q := by
  unfold rest2; simp

lemma q_not_mem_rest2 (N : Finset V) (p q : V) : q ∉ rest2 N p q := by
  unfold rest2; simp

lemma rest2_subset (N : Finset V) (p q : V) : rest2 N p q ⊆ N :=
  (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)

lemma card_rest2 {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    (rest2 N p q).card + 2 = N.card := by
  have h := rest2_eq hp hq hpq
  have hpn : p ∉ insert q (rest2 N p q) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hpq, p_not_mem_rest2 N p q⟩
  conv_rhs => rw [h]
  rw [Finset.card_insert_of_notMem hpn, Finset.card_insert_of_notMem (q_not_mem_rest2 N p q)]

lemma sum_rest2 {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) (f : V → ℕ) :
    ∑ x ∈ N, f x = f p + f q + ∑ x ∈ rest2 N p q, f x := by
  have hpn : p ∉ insert q (rest2 N p q) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hpq, p_not_mem_rest2 N p q⟩
  conv_lhs => rw [rest2_eq hp hq hpq]
  rw [Finset.sum_insert hpn, Finset.sum_insert (q_not_mem_rest2 N p q)]; ring

lemma ind (b : Prop) [Decidable b] : (if b then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega

lemma dg_rest2 {N : Finset V} {p q x : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    dg G x N = (if G.Adj x p then 1 else 0) + (if G.Adj x q then 1 else 0)
      + dg G x (rest2 N p q) := by
  unfold dg; exact sum_rest2 hp hq hpq _

lemma P_rest2 {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    P G N = P G (rest2 N p q) + 2 * (dg G p (rest2 N p q) + dg G q (rest2 N p q))
      + 2 * (if G.Adj p q then 1 else 0) := by
  have hpn : p ∉ insert q (rest2 N p q) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hpq, p_not_mem_rest2 N p q⟩
  conv_lhs => rw [rest2_eq hp hq hpq]
  rw [P_insert hpn, P_insert (q_not_mem_rest2 N p q)]
  unfold dg; rw [Finset.sum_insert (q_not_mem_rest2 N p q)]; ring

lemma cr_rest2_N {N : Finset V} {p q : V} (hp : p ∈ N) (hq : q ∈ N) (hpq : p ≠ q) :
    cr G (rest2 N p q) N = P G (rest2 N p q) + dg G p (rest2 N p q) + dg G q (rest2 N p q) := by
  have h1 : ({p, q} : Finset V) ∪ rest2 N p q = N := by
    ext x
    by_cases hxp : x = p <;> by_cases hxq : x = q <;> simp_all [rest2]
  have hdis : Disjoint ({p, q} : Finset V) (rest2 N p q) := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨p_not_mem_rest2 N p q, q_not_mem_rest2 N p q⟩
  set R := rest2 N p q
  have h2 : cr G R N = cr G R ({p, q} ∪ R) := by rw [h1]
  rw [h2, cr_union_right hdis, cr_symm R {p, q}]
  have : cr G ({p, q} : Finset V) R = dg G p R + dg G q R := by
    unfold cr; rw [Finset.sum_insert (by simpa using hpq), Finset.sum_singleton]
  rw [this]; unfold P; ring

/-- A vertex with fewer neighbours in `O` than `|O|` has a non-neighbour there. -/
lemma exists_nonadj {v : V} {O : Finset V} (h : dg G v O < O.card) : ∃ r ∈ O, ¬ G.Adj v r := by
  by_contra hcon
  push Not at hcon
  rw [dg_eq_card_of_clq hcon] at h
  omega

lemma exists_nonadj_pair {S : Finset V} (h : ¬ Clq G S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b := by
  unfold Clq at h; push Not at h
  obtain ⟨a, ha, b, hb, hab, h⟩ := h
  exact ⟨a, ha, b, hb, hab, h⟩

lemma clq_of_P {S : Finset V} (h : S.card * (S.card - 1) ≤ P G S) : Clq G S := by
  intro x hx y hy hxy
  by_contra hadj
  have hP := P_rest2 (G := G) hx hy hxy
  have h1 := P_le (G := G) (rest2 S x y)
  have h2 := card_rest2 hx hy hxy
  have h3 := dg_le_card (G := G) x (rest2 S x y)
  have h4 := dg_le_card (G := G) y (rest2 S x y)
  simp [hadj] at hP
  set k := (rest2 S x y).card
  have : S.card = k + 2 := by omega
  rw [this] at h
  have : (k + 2) * (k + 2 - 1) = k * (k - 1) + 4 * k + 2 := by
    rcases k with _ | k
    · simp
    · simp; ring
  nlinarith

/-- Two non-adjacent vertices in a set with independence number two dominate the rest. -/
lemma cover_two_alpha2 {S A : Finset V} {b c : V} (hAS : A ⊆ S) (hb : b ∈ S) (hc : c ∈ S)
    (hbA : b ∉ A) (hcA : c ∉ A) (hbc : b ≠ c) (nbc : ¬ G.Adj b c) (hα : AlphaLe G S 2) :
    A.card ≤ dg G b A + dg G c A := by
  have hcov : A ⊆ A.filter (G.Adj b) ∪ A.filter (G.Adj c) := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_filter]
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have n1 := h1 ha; have n2 := h2 ha
    have hI : Indep G {b, c, a} := by
      intro p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hpq
        | exact nbc | exact n1 | exact n2
        | exact fun h => nbc h.symm | exact fun h => n1 h.symm | exact fun h => n2 h.symm
    have hsub : ({b, c, a} : Finset V) ⊆ S := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hb
      · exact hc
      · exact hAS ha
    have := hα _ hsub hI
    have hba : b ≠ a := fun h => hbA (h ▸ ha)
    have hca : c ≠ a := fun h => hcA (h ▸ ha)
    rw [Finset.card_insert_of_notMem (by simp [hbc, hba]),
      Finset.card_insert_of_notMem (by simp [hca]), Finset.card_singleton] at this
    omega
  have := Finset.card_le_card hcov
  have := Finset.card_union_le (A.filter (G.Adj b)) (A.filter (G.Adj c))
  rw [dg_eq_card, dg_eq_card]
  omega

/-! ### The terminal lemma -/

/-- Sneiderman's Lemma 2.7, in the colour graph: in an admissible set with independence number
two and no `K6`, no vertex has exactly five non-neighbours and at least seven neighbours. -/
lemma terminal {C : Finset V} (hA : Adm G C) (hα : AlphaLe G C 2) (hK : ¬ HasK6 G C)
    {w : V} (hw : w ∈ C) (h5 : (nn G w C).card = 5) (h7 : 7 ≤ dg G w C) : False := by
  set A := nn G w C with hAdef
  set B := nb G w C with hBdef
  have hAq : Clq G A := nn_clq hw hα
  have hPA : P G A = 20 := by rw [P_of_clq hAq, h5]
  have hAC : A ⊆ C := nn_subset w C
  have hBC : B ⊆ C := nb_subset w C
  have hdisj : Disjoint B A := disjoint_nb_nn w C
  -- (i) the seven-set cap
  have cap : ∀ b ∈ B, ∀ c ∈ B, b ≠ c →
      dg G b A + dg G c A + (if G.Adj b c then 1 else 0) ≤ 6 := by
    intro b hb c hc hbc
    have hbA : b ∉ A := Finset.disjoint_left.mp hdisj hb
    have hcA : c ∉ A := Finset.disjoint_left.mp hdisj hc
    have hbn : b ∉ insert c A := by
      rw [Finset.mem_insert, not_or]; exact ⟨hbc, hbA⟩
    have hcard : (insert b (insert c A)).card = 7 := by
      rw [Finset.card_insert_of_notMem hbn, Finset.card_insert_of_notMem hcA, h5]
    have hsub : insert b (insert c A) ⊆ C :=
      Finset.insert_subset (hBC hb) (Finset.insert_subset (hBC hc) hAC)
    have := hA _ hsub hcard
    rw [P_insert hbn, P_insert hcA, hPA] at this
    have : dg G b (insert c A) = (if G.Adj b c then 1 else 0) + dg G b A := by
      unfold dg; rw [Finset.sum_insert hcA]
    omega
  -- (ii) non-adjacent pairs of `B` dominate `A`
  have dom : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → ¬ G.Adj b c → 5 ≤ dg G b A + dg G c A := by
    intro b hb c hc hbc nbc
    have := cover_two_alpha2 hAC (hBC hb) (hBC hc) (Finset.disjoint_left.mp hdisj hb)
      (Finset.disjoint_left.mp hdisj hc) hbc nbc hα
    omega
  set D := B.filter (fun b => 3 ≤ dg G b A)
  set E := B.filter (fun b => ¬ 3 ≤ dg G b A)
  have hDE : D.card + E.card = B.card := Finset.card_filter_add_card_filter_not _
  have hDind : Indep G D := by
    intro b hb c hc hbc hadj
    rw [Finset.mem_filter] at hb hc
    have := cap b hb.1 c hc.1 hbc
    simp [hadj] at this; omega
  have hD2 : D.card ≤ 2 := hα D ((Finset.filter_subset _ _).trans hBC) hDind
  have hEq : Clq G E := by
    intro b hb c hc hbc
    rw [Finset.mem_filter] at hb hc
    by_contra nbc
    have := dom b hb.1 c hc.1 hbc nbc
    omega
  have hwE : w ∉ E := fun h => v_not_mem_nb w C ((Finset.filter_subset _ _) h)
  have hBc : B.card = dg G w C := card_nb w C
  have hq : Clq G (insert w E) :=
    clq_insert hEq (fun x hx _ => (mem_nb.mp ((Finset.filter_subset _ _) hx)).2)
  have hsub : insert w E ⊆ C := Finset.insert_subset hw ((Finset.filter_subset _ _).trans hBC)
  exact hK (hasK6_of_clq hsub (by rw [Finset.card_insert_of_notMem hwE]; omega) hq)

/-! ### Eleven vertices with independence number two -/

/-- An eleven-vertex set with independence number two and no `K6` spans at least 29 edges. -/
lemma P_ge_58 {U : Finset V} (hU : U.card = 11) (hα : AlphaLe G U 2) (hK : ¬ HasK6 G U) :
    58 ≤ P G U := by
  have hdeg : ∀ x ∈ U, 5 ≤ dg G x U := by
    intro x hx; have := dg_ge_of_alpha2 hx hα hK; omega
  by_cases hex : ∃ x ∈ U, dg G x U = 5
  swap
  · push Not at hex
    have : ∀ x ∈ U, 6 ≤ dg G x U := fun x hx => by
      have := hdeg x hx; have := hex x hx; omega
    rw [P_eq_sum]
    calc 58 ≤ ∑ _x ∈ U, 6 := by rw [Finset.sum_const, smul_eq_mul, hU]; omega
      _ ≤ ∑ x ∈ U, dg G x U := Finset.sum_le_sum this
  obtain ⟨x, hx, hx5⟩ := hex
  have hAc : (nn G x U).card = 5 := by have := card_split (G := G) hx; omega
  have hBc : (nb G x U).card = 5 := by rw [card_nb, hx5]
  have hAq : Clq G (nn G x U) := nn_clq hx hα
  have hPA : P G (nn G x U) = 20 := by rw [P_of_clq hAq, hAc]
  have hsplit := P_split (G := G) hx
  rw [hx5, hPA] at hsplit
  -- some pair of `(nb G x U)` is non-adjacent
  have hBnq : ¬ Clq G (nb G x U) := by
    intro hq
    have hq' : Clq G (insert x (nb G x U)) :=
      clq_insert hq (fun y hy _ => (mem_nb.mp hy).2)
    exact hK (hasK6_of_clq (Finset.insert_subset hx (nb_subset x U))
      (by rw [Finset.card_insert_of_notMem (v_not_mem_nb x U)]; omega) hq')
  obtain ⟨b, hb, c, hc, hbc, nbc⟩ := exists_nonadj_pair hBnq
  have hdisj : Disjoint (nb G x U) (nn G x U) := disjoint_nb_nn x U
  have hdom := cover_two_alpha2 (nn_subset x U) (nb_subset x U hb) (nb_subset x U hc)
    (Finset.disjoint_left.mp hdisj hb) (Finset.disjoint_left.mp hdisj hc) hbc nbc hα
  rw [hAc] at hdom
  have hOc : (rest2 (nb G x U) b c).card = 3 := by have := card_rest2 hb hc hbc; omega
  -- each other vertex of `(nb G x U)` has degree at least five
  have hO : ∀ o ∈ (rest2 (nb G x U) b c), 4 ≤ dg G o (nn G x U) + dg G o (nb G x U) := by
    intro o ho
    have hoB : o ∈ (nb G x U) := rest2_subset (nb G x U) b c ho
    have := dg_split (G := G) hx hoB
    have := hdeg o (nb_subset x U hoB)
    omega
  have hsumO : 4 * 3 ≤ ∑ o ∈ (rest2 (nb G x U) b c), (dg G o (nn G x U) + dg G o (nb G x U)) := by
    calc 4 * 3 = ∑ _o ∈ (rest2 (nb G x U) b c), 4 := by rw [Finset.sum_const, smul_eq_mul, hOc]
      _ ≤ ∑ o ∈ (rest2 (nb G x U) b c), (dg G o (nn G x U) + dg G o (nb G x U)) := Finset.sum_le_sum hO
  rw [Finset.sum_add_distrib] at hsumO
  -- `P (nb G x U) + 2 cr (nb G x U) (nn G x U)`
  have hPB := P_rest2 (G := G) hb hc hbc
  simp only [nbc, if_false, mul_zero, add_zero] at hPB
  have hcrBA : cr G (nb G x U) (nn G x U) = dg G b (nn G x U) + dg G c (nn G x U) + ∑ o ∈ (rest2 (nb G x U) b c), dg G o (nn G x U) := by
    unfold cr; exact sum_rest2 hb hc hbc _
  have hcrOB : ∑ o ∈ (rest2 (nb G x U) b c), dg G o (nb G x U) = P G (rest2 (nb G x U) b c) + dg G b (rest2 (nb G x U) b c) + dg G c (rest2 (nb G x U) b c) := by
    have := cr_rest2_N (G := G) hb hc hbc
    unfold cr at this; exact this
  have hPO := P_le (G := G) (rest2 (nb G x U) b c)
  rw [hOc] at hPO
  omega

end Erdos617
