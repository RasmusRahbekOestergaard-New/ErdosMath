import Mathlib

/-!
# Erdős Problem 617, r = 6: basic counting

We work with a simple graph `G` on a type `V` and count edges inside finite vertex sets.
All edge counts are *doubled*: `P G W` is the number of ordered adjacent pairs in `W`,
that is twice the number of edges of `G[W]`. This avoids division throughout.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of neighbours of `v` in `W`. -/
def dg (v : V) (W : Finset V) : ℕ := ∑ w ∈ W, if G.Adj v w then 1 else 0

/-- Number of ordered adjacent pairs `(a, b)` with `a ∈ A`, `b ∈ B`. -/
def cr (A B : Finset V) : ℕ := ∑ a ∈ A, dg G a B

/-- Twice the number of edges inside `W`. -/
def P (W : Finset V) : ℕ := cr G W W

/-- `S` is independent. -/
def Indep (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y

/-- `S` is a clique. -/
def Clq (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y

/-- Every independent subset of `W` has at most `s` elements. -/
def AlphaLe (W : Finset V) (s : ℕ) : Prop := ∀ S ⊆ W, Indep G S → S.card ≤ s

/-- `W` contains a clique on six vertices. -/
def HasK6 (W : Finset V) : Prop := ∃ B ⊆ W, B.card = 6 ∧ Clq G B

/-- Every seven vertices of `W` span at most sixteen edges. -/
def Adm (W : Finset V) : Prop := ∀ S ⊆ W, S.card = 7 → P G S ≤ 32

variable {G}

/-! ### Degrees -/

lemma dg_eq_card (v : V) (W : Finset V) : dg G v W = (W.filter (G.Adj v)).card := by
  rw [dg, Finset.card_filter]

lemma dg_union {v : V} {A B : Finset V} (h : Disjoint A B) :
    dg G v (A ∪ B) = dg G v A + dg G v B := by
  unfold dg; rw [Finset.sum_union h]

lemma dg_le_card (v : V) (W : Finset V) : dg G v W ≤ W.card := by
  rw [dg_eq_card]; exact Finset.card_filter_le _ _

lemma dg_mono {v : V} {A B : Finset V} (h : A ⊆ B) : dg G v A ≤ dg G v B := by
  rw [dg_eq_card, dg_eq_card]; exact Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma dg_singleton (v w : V) : dg G v {w} = if G.Adj v w then 1 else 0 := by
  unfold dg; rw [Finset.sum_singleton]

lemma dg_self_insert {v : V} {W : Finset V} : dg G v (insert v W) = dg G v W := by
  by_cases hv : v ∈ W
  · rw [Finset.insert_eq_of_mem hv]
  · unfold dg; rw [Finset.sum_insert hv]; simp

lemma dg_erase_self (v : V) (W : Finset V) : dg G v (W.erase v) = dg G v W := by
  by_cases hv : v ∈ W
  · conv_rhs => rw [← Finset.insert_erase hv]
    rw [dg_self_insert]
  · rw [Finset.erase_eq_of_notMem hv]

lemma dg_le_card_erase {v : V} {W : Finset V} (hv : v ∈ W) : dg G v W ≤ W.card - 1 := by
  rw [← dg_erase_self, ← Finset.card_erase_of_mem hv]; exact dg_le_card _ _

lemma dg_eq_card_of_clq {v : V} {W : Finset V} (h : ∀ w ∈ W, G.Adj v w) : dg G v W = W.card := by
  rw [dg_eq_card, Finset.filter_true_of_mem h]

lemma dg_eq_zero_of {v : V} {W : Finset V} (h : ∀ w ∈ W, ¬ G.Adj v w) : dg G v W = 0 := by
  unfold dg; exact Finset.sum_eq_zero (fun w hw => by simp [h w hw])

/-- non-neighbours of `v` in `W`, other than `v` itself -/
lemma card_eq_dg_add_nonnbrs (v : V) (W : Finset V) (hv : v ∈ W) :
    W.card = 1 + dg G v W + ((W.erase v).filter (fun w => ¬ G.Adj v w)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := W.erase v) (p := G.Adj v)
  rw [Finset.card_erase_of_mem hv] at h1
  rw [dg_eq_card, ← dg_eq_card, ← dg_erase_self, dg_eq_card]
  have : 1 ≤ W.card := Finset.card_pos.mpr ⟨v, hv⟩
  omega

/-! ### Cross counts -/

lemma cr_symm (A B : Finset V) : cr G A B = cr G B A := by
  unfold cr dg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  simp [G.adj_comm]

lemma cr_union_left {A B C : Finset V} (h : Disjoint A B) :
    cr G (A ∪ B) C = cr G A C + cr G B C := by
  unfold cr; rw [Finset.sum_union h]

lemma cr_union_right {A B C : Finset V} (h : Disjoint B C) :
    cr G A (B ∪ C) = cr G A B + cr G A C := by
  unfold cr; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => dg_union h)

lemma cr_le (A B : Finset V) : cr G A B ≤ A.card * B.card := by
  unfold cr
  calc ∑ a ∈ A, dg G a B ≤ ∑ _a ∈ A, B.card := Finset.sum_le_sum (fun a _ => dg_le_card a B)
    _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul]

lemma cr_singleton_left (v : V) (B : Finset V) : cr G {v} B = dg G v B := by
  simp [cr]

lemma cr_mono_right {A B C : Finset V} (h : B ⊆ C) : cr G A B ≤ cr G A C :=
  Finset.sum_le_sum (fun a _ => dg_mono h)

lemma cr_mono_left {A B C : Finset V} (h : A ⊆ B) : cr G A C ≤ cr G B C :=
  Finset.sum_le_sum_of_subset h

/-! ### Doubled edge counts -/

lemma P_union {A B : Finset V} (h : Disjoint A B) :
    P G (A ∪ B) = P G A + P G B + 2 * cr G A B := by
  unfold P
  rw [cr_union_left h, cr_union_right h, cr_union_right h, cr_symm B A]
  ring

lemma P_empty : P G (∅ : Finset V) = 0 := by simp [P, cr]

lemma P_singleton (v : V) : P G {v} = 0 := by
  simp [P, cr, dg]

lemma P_insert {v : V} {W : Finset V} (hv : v ∉ W) : P G (insert v W) = P G W + 2 * dg G v W := by
  rw [Finset.insert_eq, P_union (Finset.disjoint_singleton_left.mpr hv), P_singleton,
    cr_singleton_left]
  ring

lemma P_even (W : Finset V) : Even (P G W) := by
  induction W using Finset.induction_on with
  | empty => simp [P_empty]
  | insert v W hv ih =>
    rw [P_insert hv]; exact ih.add (even_two_mul _)

lemma P_le (W : Finset V) : P G W ≤ W.card * (W.card - 1) := by
  unfold P cr
  calc ∑ a ∈ W, dg G a W ≤ ∑ _a ∈ W, (W.card - 1) :=
        Finset.sum_le_sum (fun a ha => dg_le_card_erase ha)
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

lemma P_mono {A B : Finset V} (h : A ⊆ B) : P G A ≤ P G B := by
  have := P_union (G := G) (Finset.disjoint_sdiff : Disjoint A (B \ A))
  rw [Finset.union_sdiff_of_subset h] at this
  omega

lemma P_eq_sum (W : Finset V) : P G W = ∑ v ∈ W, dg G v W := rfl

lemma P_of_clq {W : Finset V} (h : Clq G W) : P G W = W.card * (W.card - 1) := by
  unfold P cr
  calc ∑ a ∈ W, dg G a W = ∑ _a ∈ W, (W.card - 1) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [← dg_erase_self, dg_eq_card_of_clq, Finset.card_erase_of_mem ha]
        intro w hw
        exact h a ha w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

lemma P_of_indep {W : Finset V} (h : Indep G W) : P G W = 0 := by
  unfold P cr
  refine Finset.sum_eq_zero (fun a ha => ?_)
  refine Finset.sum_eq_zero (fun b hb => ?_)
  by_cases hab : a = b
  · subst hab; simp
  · simp [h a ha b hb hab]

/-! ### Monotonicity of the structural predicates -/

lemma Indep.mono {S T : Finset V} (h : Indep G T) (hST : S ⊆ T) : Indep G S :=
  fun x hx y hy hxy => h x (hST hx) y (hST hy) hxy

lemma Clq.mono {S T : Finset V} (h : Clq G T) (hST : S ⊆ T) : Clq G S :=
  fun x hx y hy hxy => h x (hST hx) y (hST hy) hxy

lemma AlphaLe.mono {W W' : Finset V} {s : ℕ} (h : AlphaLe G W s) (hW : W' ⊆ W) :
    AlphaLe G W' s :=
  fun S hS hI => h S (hS.trans hW) hI

lemma AlphaLe.weaken {W : Finset V} {s t : ℕ} (h : AlphaLe G W s) (hst : s ≤ t) :
    AlphaLe G W t :=
  fun S hS hI => (h S hS hI).trans hst

lemma HasK6.mono {W W' : Finset V} (h : HasK6 G W') (hW : W' ⊆ W) : HasK6 G W := by
  obtain ⟨B, hB, hc, hq⟩ := h
  exact ⟨B, hB.trans hW, hc, hq⟩

lemma Adm.mono {W W' : Finset V} (h : Adm G W) (hW : W' ⊆ W) : Adm G W' :=
  fun S hS hc => h S (hS.trans hW) hc

lemma hasK6_of_clq {W B : Finset V} (hB : B ⊆ W) (hc : 6 ≤ B.card) (hq : Clq G B) :
    HasK6 G W := by
  obtain ⟨B', hB', hc'⟩ := Finset.exists_subset_card_eq hc
  exact ⟨B', hB'.trans hB, hc', hq.mono hB'⟩

lemma indep_insert {v : V} {S : Finset V} (hS : Indep G S) (hv : ∀ x ∈ S, ¬ G.Adj v x) :
    Indep G (insert v S) := by
  intro x hx y hy hxy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact hv y hy
  · exact fun h => hv x hx h.symm
  · exact hS x hx y hy hxy

lemma clq_insert {v : V} {S : Finset V} (hS : Clq G S) (hv : ∀ x ∈ S, x ≠ v → G.Adj v x) :
    Clq G (insert v S) := by
  intro x hx y hy hxy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact hv y hy (Ne.symm hxy)
  · exact (hv x hx hxy).symm
  · exact hS x hx y hy hxy

/-- A seven-vertex admissible set is not a clique; more precisely the clique `B` of size six
absorbs at most one neighbour of any outside vertex. -/
lemma Adm.dg_clq6_le_one {W B : Finset V} (hA : Adm G W) (hBW : B ⊆ W) (hB : B.card = 6)
    (hq : Clq G B) {x : V} (hx : x ∈ W) (hxB : x ∉ B) : dg G x B ≤ 1 := by
  have h7 : (insert x B).card = 7 := by rw [Finset.card_insert_of_notMem hxB, hB]
  have hsub : insert x B ⊆ W := Finset.insert_subset hx hBW
  have := hA _ hsub h7
  rw [P_insert hxB, P_of_clq hq, hB] at this
  omega

end Erdos617
