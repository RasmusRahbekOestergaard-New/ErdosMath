import Erdos1182.Greedy

/-!
# Erdős Problem 1182: definitions and the basic facts

Erdős Problem 1182 ([erdosproblems.com/1182](https://www.erdosproblems.com/1182)), a problem of
Burr, Erdős, Faudree, Rousseau and Schelp. A connected graph `G` on `n` vertices always has
`R(K₃, G) ≥ 2n - 1`; call it *good* if equality holds. `f n` is the largest number of edges of a
good connected graph on `n` vertices, and `F n` is the largest `q` such that every connected graph
on `n` vertices with at most `q` edges is good. Estimate `f` and `F`.

The definitions `graphRamsey`, `IsTriangleGood`, `f` and `F` are copied from
`google-deepmind/formal-conjectures` (`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/
Ramsey.lean` and `FormalConjectures/ErdosProblems/1182.lean`, Apache 2.0), so that the theorems
here are about the same objects. This project needs only Mathlib.

## Main results

* `ramsey_ge`: `2n - 1 ≤ R(K₃, G)` for every connected `G` on `n` vertices
  (formal-conjectures' `erdos_1182.variants.ramsey_ge`). This includes the finiteness of
  `R(K₃, G)`, proved here through `R(K₃, G) ≤ n²`.
* `chvatal`: every tree is good (Chvátal 1977, formal-conjectures' `erdos_1182.variants.chvatal`).
* `F_ge_pred`: `n - 1 ≤ F n` for `n ≥ 2` (formal-conjectures' `erdos_1182.variants.F_ge_pred`).
* `not_good_of_host`: a connected `G` that does not embed in the complement of some triangle-free
  graph on `2n - 1` vertices is not good, and `F_lt_of_not_good` turns this into `F n < e(G)`.
  This is the criterion behind every known upper bound on `F`.
* `complete_not_good`, `F_lt_choose`: `Kₙ` is not good for `n ≥ 3` (the host is the odd cycle
  `C_{2n-1}`), so `F n < n.choose 2`.
-/

open Finset

namespace Erdos1182

/-- The two-colour graph Ramsey number, as in formal-conjectures: the least `n` such that every
graph `C` on `Fin n` contains `G` or has `H` in its complement. -/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- `G` on `n` vertices is good (`3`-good in [BEFRS80]) if `R(K₃, G) = 2n - 1`. -/
def IsTriangleGood {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  graphRamsey (⊤ : SimpleGraph (Fin 3)) G = 2 * n - 1

/-- `f n`: the largest number of edges of a connected good graph on `n` vertices. -/
noncomputable def f (n : ℕ) : ℕ :=
  sSup {q : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.edgeSet.ncard = q ∧ IsTriangleGood G}

/-- `F n`: the largest `q ≤ n.choose 2` such that every connected graph on `n` vertices with at
most `q` edges is good. -/
noncomputable def F (n : ℕ) : ℕ :=
  sSup {q : ℕ | q ≤ n.choose 2 ∧
    ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsTriangleGood G}

/-- The set whose infimum is `R(K₃, G)`. -/
def RamseySet {n : ℕ} (G : SimpleGraph (Fin n)) : Set ℕ :=
  { N : ℕ | ∀ (C : SimpleGraph (Fin N)), (⊤ : SimpleGraph (Fin 3)).IsContained C ∨
    G.IsContained Cᶜ }

lemma graphRamsey_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphRamsey (⊤ : SimpleGraph (Fin 3)) G = sInf (RamseySet G) := rfl

/-! ## Big neighbourhoods -/

/-- If some vertex `x` of `C` has at least `n` neighbours, then either `C` has a triangle, or the
neighbourhood of `x` is a clique of `Cᶜ` and every graph on `n` vertices embeds in `Cᶜ`. -/
lemma big_nbhd {W : Type*} [Fintype W] (C : SimpleGraph W) [DecidableRel C.Adj] (x : W) {n : ℕ}
    (hx : n ≤ (univ.filter (C.Adj x)).card) (G : SimpleGraph (Fin n)) :
    (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ := by
  classical
  set S := univ.filter (C.Adj x)
  by_cases h : ∃ a ∈ S, ∃ b ∈ S, C.Adj a b
  · obtain ⟨a, ha, b, hb, hab⟩ := h
    left
    rw [← SimpleGraph.not_cliqueFree_iff_top_isContained]
    intro hfree
    apply hfree {x, a, b}
    rw [SimpleGraph.is3Clique_triple_iff]
    exact ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2, hab⟩
  · push Not at h
    right
    obtain ⟨e⟩ : Nonempty (Fin n ↪ S) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hx)
    refine ⟨⟨⟨fun i => (e i).1, fun {i j} hij => ?_⟩, fun i j hij => e.injective
      (Subtype.ext hij)⟩⟩
    have hne : (e i).1 ≠ (e j).1 := fun h => G.ne_of_adj hij (e.injective (Subtype.ext h))
    exact ⟨hne, h _ (e i).2 _ (e j).2⟩

/-- In `Cᶜ`, the non-neighbours of `x` other than `x` are the `C`-neighbours of `x`. -/
lemma compl_nonnbrs {W : Type*} [Fintype W] [DecidableEq W] (C : SimpleGraph W)
    [DecidableRel C.Adj] (x : W) :
    univ.filter (fun y => y ≠ x ∧ ¬ Cᶜ.Adj x y) = univ.filter (C.Adj x) := by
  ext y
  simp only [mem_filter, mem_univ, true_and, SimpleGraph.compl_adj, not_and, not_not]
  constructor
  · rintro ⟨hne, h⟩; exact h (Ne.symm hne)
  · intro h; exact ⟨(C.ne_of_adj h).symm, fun _ => h⟩

/-- The degree dichotomy: either `C` has a triangle, or every graph on `n` vertices lies in
`Cᶜ`, or every vertex of `C` has at most `n - 1` neighbours. -/
lemma dichotomy {W : Type*} [Fintype W] (C : SimpleGraph W) [DecidableRel C.Adj] {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ ∨
      ∀ x, (univ.filter (C.Adj x)).card ≤ n - 1 := by
  by_cases h : ∃ x, n ≤ (univ.filter (C.Adj x)).card
  · obtain ⟨x, hx⟩ := h
    rcases big_nbhd C x hx G with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · push Not at h
    exact Or.inr (Or.inr fun x => by have := h x; lia)

/-! ## Finiteness: `R(K₃, G) ≤ n²` -/

lemma sq_mem_ramseySet {n : ℕ} (G : SimpleGraph (Fin n)) : n * n ∈ RamseySet G := by
  classical
  intro C
  rcases dichotomy C G with h | h | hdeg
  · exact Or.inl h
  · exact Or.inr h
  right
  apply greedy_isContained G Cᶜ (fun v => v.val) (n - 1) (n - 1)
  · intro u v huv h; exact G.ne_of_adj huv (Fin.ext h)
  · intro v
    calc (univ.filter (fun w => G.Adj v w ∧ w.val < v.val)).card ≤ (univ.erase v).card := by
          apply card_le_card
          intro w hw
          simp only [mem_filter, mem_univ, true_and] at hw
          exact mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm, mem_univ _⟩
      _ = n - 1 := by simp
  · intro x; rw [compl_nonnbrs]; exact hdeg x
  · simp only [Fintype.card_fin]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; nlinarith

lemma ramseySet_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) : (RamseySet G).Nonempty :=
  ⟨_, sq_mem_ramseySet G⟩

/-! ## The lower bound `2n - 1 ≤ R(K₃, G)` -/

/-- The complete bipartite colouring of `Fin N` with sides `{v < n - 1}` and `{v ≥ n - 1}`. -/
def bip (n N : ℕ) : SimpleGraph (Fin N) where
  Adj u v := (u.val < n - 1) ≠ (v.val < n - 1)
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

lemma bip_triangleFree (n N : ℕ) : ¬ (⊤ : SimpleGraph (Fin 3)).IsContained (bip n N) := by
  rintro ⟨g⟩
  have h01 := g.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
  have h02 := g.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by decide)
  have h12 := g.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide)
  simp only [bip] at h01 h02 h12
  have key : ∀ p q r : Prop, (p ≠ q) → (p ≠ r) → (q ≠ r) → False := by
    intro p q r h1 h2 h3
    by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp_all
  exact key _ _ _ h01 h02 h12

/-- A connected graph on `n` vertices does not embed in the complement of `bip n N` when
`N ≤ 2n - 2`: the complement is two cliques of size at most `n - 1`. -/
lemma not_isContained_compl_bip {n N : ℕ} (hN : N ≤ 2 * n - 2) (G : SimpleGraph (Fin n))
    (hG : G.Connected) : ¬ G.IsContained (bip n N)ᶜ := by
  classical
  rintro ⟨g⟩
  have hn : 0 < n := Fintype.card_pos_iff.mpr hG.nonempty |>.trans_eq (Fintype.card_fin n)
  set side : Fin n → Prop := fun v => (g.toHom v).val < n - 1
  -- adjacent vertices land on the same side
  have hwalk : ∀ {u v} (p : G.Walk u v), side u ↔ side v := by
    intro u v p
    induction p with
    | nil => rfl
    | cons h _ ih =>
      have := g.toHom.map_adj h
      simp only [SimpleGraph.compl_adj, bip, ne_eq, not_not] at this
      exact (propext_iff.mp this.2).trans ih
  have hall : ∀ v, side v ↔ side ⟨0, hn⟩ := fun v =>
    hwalk ((hG.preconnected v ⟨0, hn⟩).some)
  -- the image lies in one side, which has at most `n - 1` elements
  set T : Finset (Fin N) := if side ⟨0, hn⟩ then univ.filter (fun w => w.val < n - 1)
    else univ.filter (fun w => ¬ w.val < n - 1)
  have himg : univ.image g.toHom ⊆ T := by
    intro w hw
    obtain ⟨v, -, rfl⟩ := mem_image.mp hw
    have := hall v
    by_cases h0 : side ⟨0, hn⟩
    · simp only [T, if_pos h0, mem_filter, mem_univ, true_and]; exact this.mpr h0
    · simp only [T, if_neg h0, mem_filter, mem_univ, true_and]; exact fun h => h0 (this.mp h)
  have hT : T.card ≤ n - 1 := by
    by_cases h0 : side ⟨0, hn⟩
    · simp only [T, if_pos h0]
      calc (univ.filter (fun w : Fin N => w.val < n - 1)).card ≤ (range (n - 1)).card := by
            apply card_le_card_of_injOn (fun w => w.val)
            · intro w hw; simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hw
              simpa using hw
            · intro a _ b _ h; exact Fin.ext h
        _ = n - 1 := card_range _
    · simp only [T, if_neg h0]
      calc (univ.filter (fun w : Fin N => ¬ w.val < n - 1)).card
          ≤ (range (N - (n - 1))).card := by
            apply card_le_card_of_injOn (fun w => w.val - (n - 1))
            · intro w hw; simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hw
              simp only [coe_range, Set.mem_Iio]; have := w.isLt; lia
            · intro a ha b hb h
              simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ha hb
              exact Fin.ext (by simp only at h; lia)
        _ ≤ n - 1 := by rw [card_range]; lia
  have := card_le_card himg
  rw [card_image_of_injective _ g.injective, card_univ, Fintype.card_fin] at this
  lia

lemma not_mem_ramseySet {n N : ℕ} (hN : N ≤ 2 * n - 2) (G : SimpleGraph (Fin n))
    (hG : G.Connected) : N ∉ RamseySet G := fun h =>
  (h (bip n N)).elim (bip_triangleFree n N) (not_isContained_compl_bip hN G hG)

/-- `2n - 1 ≤ R(K₃, G)` for every connected `G` on `n` vertices. -/
theorem ramsey_ge {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    2 * n - 1 ≤ graphRamsey (⊤ : SimpleGraph (Fin 3)) G := by
  rw [graphRamsey_eq]
  refine le_csInf (ramseySet_nonempty G) fun N hN => ?_
  by_contra h
  exact not_mem_ramseySet (by lia) G hG hN

/-! ## Trees: Chvátal's theorem -/

section Tree

variable {V : Type*} {T : SimpleGraph V}

/-- In a tree, adjacent vertices have different distances from any root. -/
lemma tree_dist_ne_of_adj (hT : T.IsTree) (r : V) {u v : V} (huv : T.Adj u v) :
    T.dist r u ≠ T.dist r v := by
  classical
  intro hd
  obtain ⟨pu, hpu, hlu⟩ := hT.connected.exists_path_of_dist r u
  obtain ⟨pv, hpv, hlv⟩ := hT.connected.exists_path_of_dist r v
  by_cases hu : u ∈ pv.support
  · have h1 := SimpleGraph.Walk.length_takeUntil_lt_length hu huv.ne
    have h2 := SimpleGraph.dist_le (pv.takeUntil u hu)
    lia
  · have hv := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hpu hpv huv hu
    have h1 := SimpleGraph.Walk.length_takeUntil_lt_length hv huv.ne'
    have h2 := SimpleGraph.dist_le (pu.takeUntil v hv)
    lia

/-- In a tree, every vertex has at most one neighbour closer to the root. -/
lemma tree_eq_of_adj_dist_lt (hT : T.IsTree) (r : V) {v w₁ w₂ : V} (h₁ : T.Adj v w₁)
    (h₂ : T.Adj v w₂) (hd₁ : T.dist r w₁ < T.dist r v) (hd₂ : T.dist r w₂ < T.dist r v) :
    w₁ = w₂ := by
  classical
  obtain ⟨pv, hpv, hlv⟩ := hT.connected.exists_path_of_dist r v
  have key : ∀ w, T.Adj v w → T.dist r w < T.dist r v → w = pv.penultimate := by
    intro w hw hd
    obtain ⟨pw, hpw, hlw⟩ := hT.connected.exists_path_of_dist r w
    have hvw : v ∉ pw.support := by
      intro hv
      have h1 := SimpleGraph.Walk.length_takeUntil_le_length pw hv
      have h2 := SimpleGraph.dist_le (pw.takeUntil v hv)
      lia
    have hw' := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hpv hpw hw hvw
    exact hT.isAcyclic.eq_penultimate_of_adj_end hpv hw hw'
  rw [key w₁ h₁ hd₁, key w₂ h₂ hd₂]

end Tree

/-- Chvátal's argument: every tree on `n` vertices embeds in the complement of every
triangle-free graph on `2n - 1` vertices. -/
lemma tree_mem_ramseySet {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    2 * n - 1 ∈ RamseySet T := by
  classical
  intro C
  rcases dichotomy C T with h | h | hdeg
  · exact Or.inl h
  · exact Or.inr h
  right
  have hn : 0 < n := Fintype.card_pos_iff.mpr hT.connected.nonempty |>.trans_eq (Fintype.card_fin n)
  apply greedy_isContained T Cᶜ (fun v => T.dist ⟨0, hn⟩ v) 1 (n - 1)
  · intro u v huv; exact tree_dist_ne_of_adj hT _ huv
  · intro v
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact tree_eq_of_adj_dist_lt hT _ ha.1 hb.1 ha.2 hb.2
  · intro x; rw [compl_nonnbrs]; exact hdeg x
  · simp only [Fintype.card_fin]; lia

/-- **Chvátal's theorem** for `K₃`: every tree is good. -/
theorem chvatal {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) : IsTriangleGood T :=
  le_antisymm (by rw [graphRamsey_eq]; exact Nat.sInf_le (tree_mem_ramseySet T hT))
    (ramsey_ge T hT.connected)

/-- A connected graph on `n` vertices with at most `n - 1` edges is a tree. -/
lemma isTree_of_ncard_le {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (he : G.edgeSet.ncard ≤ n - 1) : G.IsTree := by
  have h1 := hG.card_vert_le_card_edgeSet_add_one
  have hn : 0 < n := Fintype.card_pos_iff.mpr hG.nonempty |>.trans_eq (Fintype.card_fin n)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at h1
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  exact ⟨hG, by lia⟩

/-- If `q ≤ n.choose 2` and every connected graph on `n` vertices with at most `q` edges is good,
then `q ≤ F n`. -/
theorem le_F {n q : ℕ} (hq : q ≤ n.choose 2)
    (h : ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsTriangleGood G) :
    q ≤ F n :=
  le_csSup ⟨n.choose 2, fun _ hp => hp.1⟩ ⟨hq, h⟩

/-- `F n ≥ n - 1`, from Chvátal's theorem. -/
theorem F_ge_pred {n : ℕ} (hn : 2 ≤ n) : n - 1 ≤ F n := by
  refine le_F ?_ fun G hG he => chvatal G (isTree_of_ncard_le G hG he)
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by lia⟩
  rw [show m + 2 - 1 = m + 1 by lia]
  nlinarith

/-! ## The host criterion -/

/-- If a triangle-free graph `H` on `2n - 1` vertices has no copy of `G` in its complement, then
`G` is not good. -/
theorem not_good_of_host {n : ℕ} (G : SimpleGraph (Fin n))
    (H : SimpleGraph (Fin (2 * n - 1))) (hH : ¬ (⊤ : SimpleGraph (Fin 3)).IsContained H)
    (hG : ¬ G.IsContained Hᶜ) : ¬ IsTriangleGood G := by
  intro hgood
  unfold IsTriangleGood at hgood
  rw [graphRamsey_eq] at hgood
  have hmem := Nat.sInf_mem (ramseySet_nonempty G)
  rw [hgood] at hmem
  exact (hmem H).elim hH hG

/-- A connected graph that is not good bounds `F` from above. -/
theorem F_lt_of_not_good {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hbad : ¬ IsTriangleGood G) : F n < G.edgeSet.ncard := by
  by_contra! hle
  have hbdd : BddAbove {q : ℕ | q ≤ n.choose 2 ∧
      ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsTriangleGood G} :=
    ⟨n.choose 2, fun _ hp => hp.1⟩
  have hne : ({q : ℕ | q ≤ n.choose 2 ∧
      ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsTriangleGood G}).Nonempty
      := by
    refine ⟨0, Nat.zero_le _, fun G' hG' he => ?_⟩
    have h1 := hG'.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at h1
    lia
  have hmem := Nat.sSup_mem hne hbdd
  exact hbad (hmem.2 G hG hle)

/-! ## `Kₙ` is not good -/

/-- The cycle `C_N` on `Fin N`, written with linear arithmetic only. -/
def cyc (N : ℕ) : SimpleGraph (Fin N) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val ∨ (u.val = 0 ∧ v.val + 1 = N ∧ 1 < v.val) ∨
    (v.val = 0 ∧ u.val + 1 = N ∧ 1 < u.val)
  symm := ⟨fun _ _ h => by lia⟩
  loopless := ⟨fun _ h => by lia⟩

lemma cyc_triangleFree {N : ℕ} (hN : 4 ≤ N) : ¬ (⊤ : SimpleGraph (Fin 3)).IsContained (cyc N) := by
  rintro ⟨g⟩
  have h01 := g.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
  have h02 := g.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by decide)
  have h12 := g.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide)
  simp only [cyc] at h01 h02 h12
  lia

/-- An odd cycle `C_{2n-1}` has no independent set of size `n`, so `Kₙ` does not embed in its
complement. -/
lemma complete_not_isContained_compl_cyc {n : ℕ} (hn : 2 ≤ n) :
    ¬ (⊤ : SimpleGraph (Fin n)).IsContained (cyc (2 * n - 1))ᶜ := by
  rintro ⟨g⟩
  have hadj : ∀ i j, i ≠ j → (g.toHom i) ≠ (g.toHom j) ∧ ¬ (cyc _).Adj (g.toHom i) (g.toHom j) :=
    fun i j hij => g.toHom.map_adj (by simpa using hij)
  -- `v ↦ ⌊v/2⌋` and `v ↦ ⌈v/2⌉` are injective on the image
  let h₁ : Fin n → Fin n := fun i => ⟨(g.toHom i).val / 2, by have := (g.toHom i).isLt; lia⟩
  let h₂ : Fin n → Fin n := fun i => ⟨((g.toHom i).val + 1) / 2, by
    have := (g.toHom i).isLt; lia⟩
  have inj₁ : Function.Injective h₁ := by
    intro i j hij
    by_contra hne
    obtain ⟨hne', hna⟩ := hadj i j hne
    simp only [h₁, Fin.mk.injEq] at hij
    have : (g.toHom i).val ≠ (g.toHom j).val := fun h => hne' (Fin.ext h)
    simp only [cyc] at hna
    omega
  have inj₂ : Function.Injective h₂ := by
    intro i j hij
    by_contra hne
    obtain ⟨hne', hna⟩ := hadj i j hne
    simp only [h₂, Fin.mk.injEq] at hij
    have : (g.toHom i).val ≠ (g.toHom j).val := fun h => hne' (Fin.ext h)
    simp only [cyc] at hna
    omega
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp inj₁) ⟨n - 1, by lia⟩
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp inj₂) ⟨0, by lia⟩
  simp only [h₁, h₂, Fin.mk.injEq] at hi hj
  have hij : i ≠ j := by
    rintro rfl; omega
  obtain ⟨-, hna⟩ := hadj i j hij
  have := (g.toHom i).isLt
  simp only [cyc] at hna
  omega

/-- `Kₙ` is not good for `n ≥ 3`. -/
theorem complete_not_good {n : ℕ} (hn : 3 ≤ n) : ¬ IsTriangleGood (⊤ : SimpleGraph (Fin n)) :=
  not_good_of_host _ (cyc _) (cyc_triangleFree (by lia))
    (complete_not_isContained_compl_cyc (by lia))

/-- `F n < n.choose 2` for `n ≥ 3`. -/
theorem F_lt_choose {n : ℕ} (hn : 3 ≤ n) : F n < n.choose 2 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by lia⟩⟩
  have h := F_lt_of_not_good (by lia) (⊤ : SimpleGraph (Fin n)) SimpleGraph.connected_top
    (complete_not_good hn)
  rwa [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at h

end Erdos1182
