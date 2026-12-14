/-
Brooks's theorem, vendored from google-deepmind/formal-papers
(https://github.com/google-deepmind/formal-papers, files
PaperLib/Combinatorics/SimpleGraph/Degeneracy.lean and PaperLib/Combinatorics/SimpleGraph/Brooks.lean),
licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).

Only the parts needed for Brooks's theorem and the independent-set corollary are kept; the module
system markers were removed and the code was adapted to this project's Mathlib version.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

open scoped Finset

namespace SimpleGraph

/-- Added for this project's Mathlib version. -/
theorem ncard_neighborSet {V : Type*} (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]

section EarlierNeighbors

variable {V W : Type*}

/-- The finset of indices `j < i` whose vertex `ord j` is adjacent in `G` to `ord i`. -/
def earlierNeighborFinset {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ j < i ∧ G.Adj (ord j) (ord i)

/-- Definitional expansion of `SimpleGraph.earlierNeighborFinset`. -/
theorem earlierNeighborFinset_def {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) :
    G.earlierNeighborFinset ord i =
      Finset.univ.filter fun j ↦ j < i ∧ G.Adj (ord j) (ord i) := rfl

/-- Membership characterization of `SimpleGraph.earlierNeighborFinset`. -/
@[simp, grind =]
theorem mem_earlierNeighborFinset {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ord : Fin n ≃ V} {i j : Fin n} :
    j ∈ G.earlierNeighborFinset ord i ↔ j < i ∧ G.Adj (ord j) (ord i) := by
  simp [earlierNeighborFinset]

/-- Coercion of `SimpleGraph.earlierNeighborFinset` to a subset of `Fin n`. -/
theorem coe_earlierNeighborFinset {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) :
    (G.earlierNeighborFinset ord i : Set (Fin n)) =
      {j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} := by ext j; simp

/-- The cardinality of `G.earlierNeighborFinset ord i` equals the `Set.ncard` of the
corresponding set of earlier adjacent indices. -/
theorem card_earlierNeighborFinset_eq_ncard {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) :
    #(G.earlierNeighborFinset ord i) =
      ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)).ncard := by
  rw [← coe_earlierNeighborFinset, Set.ncard_coe_finset]

/-- Every index `i : Fin n` has at most `i.val` earlier neighbors in any ordering `ord`. -/
theorem card_earlierNeighborFinset_le {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) : #(G.earlierNeighborFinset ord i) ≤ i.val := by
  simpa using Finset.card_le_card_of_injOn Fin.val
    (fun _ hj ↦ Finset.mem_range.mpr (mem_earlierNeighborFinset.mp hj).1)
    (fun _ _ _ _ h ↦ Fin.ext h)

/-- Every edge of `G` has a unique larger endpoint under any vertex ordering `ord : Fin n ≃ V`,
so `#G.edgeFinset` equals the sum of the earlier-neighbor counts over all `i : Fin n`. -/
theorem card_edgeFinset_eq_sum_card_earlierNeighborFinset {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] (ord : Fin n ≃ V) :
    #G.edgeFinset = ∑ i : Fin n, #(G.earlierNeighborFinset ord i) := by
  rw [← Finset.card_sigma]; symm
  refine Finset.card_bij (fun p _ ↦ s(ord p.2, ord p.1))
    (fun p hp ↦ mem_edgeFinset.mpr (mem_earlierNeighborFinset.mp (Finset.mem_sigma.mp hp).2).2)
    ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    have hlt₁ : p₁.2 < p₁.1 := (mem_earlierNeighborFinset.mp (Finset.mem_sigma.mp hp₁).2).1
    have hlt₂ : p₂.2 < p₂.1 := (mem_earlierNeighborFinset.mp (Finset.mem_sigma.mp hp₂).2).1
    rcases Sym2.eq_iff.mp heq with ⟨h2, h1⟩ | ⟨h21, h12⟩
    · exact Sigma.ext (ord.injective h1) (heq_of_eq (ord.injective h2))
    · exact (lt_asymm (ord.injective h21 ▸ hlt₁) (ord.injective h12 ▸ hlt₂)).elim
  · intro e he
    rw [mem_edgeFinset] at he
    induction e with
    | h u v =>
      rw [mem_edgeSet] at he
      set a : Fin n := ord.symm u; set b : Fin n := ord.symm v
      rcases lt_or_gt_of_ne (fun h ↦ he.ne (ord.symm.injective h)) with hlt | hlt
      · exact ⟨⟨b, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ b,
          mem_earlierNeighborFinset.mpr ⟨hlt, by simpa [a, b] using he⟩⟩, by simp [a, b]⟩
      · exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ a,
          mem_earlierNeighborFinset.mpr ⟨hlt, by simpa [a, b] using he.symm⟩⟩,
          by simp [a, b, Sym2.eq_swap]⟩

/-- A vertex ordering `ord : Fin n ≃ V` is a *`d`-degeneracy ordering* of `G` if every vertex
`ord i` has at most `d` neighbors `ord j` with `j < i`. -/
def IsDegeneracyOrdering (G : SimpleGraph V) (d : ℕ) {n : ℕ} (ord : Fin n ≃ V) : Prop :=
  ∀ i : Fin n, ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)).ncard ≤ d

/-- Definitional expansion of `SimpleGraph.IsDegeneracyOrdering`. -/
theorem isDegeneracyOrdering_def (G : SimpleGraph V) (d : ℕ) {n : ℕ} (ord : Fin n ≃ V) :
    G.IsDegeneracyOrdering d ord =
      ∀ i : Fin n, ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)).ncard ≤ d := rfl

/-- Logical characterization of `SimpleGraph.IsDegeneracyOrdering`. -/
@[simp, grind =]
theorem isDegeneracyOrdering_iff {G : SimpleGraph V} {d n : ℕ} {ord : Fin n ≃ V} :
    G.IsDegeneracyOrdering d ord ↔
      ∀ i : Fin n, ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)).ncard ≤ d :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsDegeneracyOrdering` via `earlierNeighborFinset`. -/
theorem isDegeneracyOrdering_iff_card_earlierNeighborFinset_le {G : SimpleGraph V}
    [DecidableRel G.Adj] {d n : ℕ} {ord : Fin n ≃ V} :
    G.IsDegeneracyOrdering d ord ↔ ∀ i : Fin n, #(G.earlierNeighborFinset ord i) ≤ d := by
  simp only [isDegeneracyOrdering_iff, card_earlierNeighborFinset_eq_ncard]

/-- Degeneracy orderings are monotone in the degeneracy bound `d`. -/
theorem IsDegeneracyOrdering.mono {G : SimpleGraph V} {d₁ d₂ n : ℕ} {ord : Fin n ≃ V}
    (h : G.IsDegeneracyOrdering d₁ ord) (hle : d₁ ≤ d₂) : G.IsDegeneracyOrdering d₂ ord :=
  fun i ↦ (h i).trans hle

/-- Passing to a spanning subgraph preserves `SimpleGraph.IsDegeneracyOrdering`. -/
theorem IsDegeneracyOrdering.mono_graph {G H : SimpleGraph V} {d n : ℕ} {ord : Fin n ≃ V}
    (h : G.IsDegeneracyOrdering d ord) (hHG : H ≤ G) : H.IsDegeneracyOrdering d ord := by
  intro i
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (h i)
  exact fun _ hj ↦ ⟨hj.1, hHG hj.2⟩

/-- Graph isomorphisms transport degeneracy orderings. -/
theorem Iso.isDegeneracyOrdering_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {d n : ℕ} {ord : Fin n ≃ V} :
    H.IsDegeneracyOrdering d (ord.trans e.toEquiv) ↔ G.IsDegeneracyOrdering d ord := by
  simp only [SimpleGraph.isDegeneracyOrdering_iff, Equiv.trans_apply, RelIso.coe_fn_toEquiv,
    e.map_adj_iff]

/-- Every vertex ordering of the edgeless graph `⊥` is a `d`-degeneracy ordering. -/
theorem isDegeneracyOrdering_bot {n : ℕ} (d : ℕ) (ord : Fin n ≃ V) :
    (⊥ : SimpleGraph V).IsDegeneracyOrdering d ord := fun _ ↦ by simp

/-- Every vertex ordering on a subsingleton vertex type is a `d`-degeneracy ordering. -/
theorem IsDegeneracyOrdering.of_subsingleton [Subsingleton V] {G : SimpleGraph V} {n : ℕ}
    (d : ℕ) (ord : Fin n ≃ V) : G.IsDegeneracyOrdering d ord := by
  intro i
  have hempty : ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)) = ∅ := by
    ext j; simp [Subsingleton.elim (ord j) (ord i)]
  simp [hempty]

/-- Edge bound from a `d`-degeneracy ordering: `#G.edgeFinset ≤ d * (Fintype.card V - 1)`. -/
theorem IsDegeneracyOrdering.card_edgeFinset_le_mul_sub_one [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d n : ℕ} {ord : Fin n ≃ V} (h : G.IsDegeneracyOrdering d ord) :
    #G.edgeFinset ≤ d * (Fintype.card V - 1) := by
  classical
  have hcard : n = Fintype.card V := by simpa [Fintype.card_fin] using Fintype.card_congr ord
  rw [G.card_edgeFinset_eq_sum_card_earlierNeighborFinset ord]
  have hord := isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp h
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_succ, Nat.eq_zero_of_le_zero (G.card_earlierNeighborFinset_le ord 0), zero_add]
    calc ∑ i : Fin m, #(G.earlierNeighborFinset ord i.succ)
        ≤ ∑ _ : Fin m, d := Finset.sum_le_sum fun i _ ↦ hord i.succ
      _ = d * m := by simp [mul_comm]
      _ = d * (Fintype.card V - 1) := by rw [← hcard, Nat.add_sub_cancel]

/-- Edge bound from a `d`-degeneracy ordering: `#G.edgeFinset ≤ d * Fintype.card V`. -/
theorem IsDegeneracyOrdering.card_edgeFinset_le [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d n : ℕ} {ord : Fin n ≃ V} (h : G.IsDegeneracyOrdering d ord) :
    #G.edgeFinset ≤ d * Fintype.card V :=
  h.card_edgeFinset_le_mul_sub_one.trans (Nat.mul_le_mul_left d (Nat.sub_le _ _))

/-- A simple graph `G` is *`d`-degenerate* if there exists a `d`-degeneracy ordering
`ord : Fin (Nat.card V) ≃ V` of its vertices. -/
def IsDegenerate (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ ord : Fin (Nat.card V) ≃ V, G.IsDegeneracyOrdering d ord

/-- Definitional expansion of `SimpleGraph.IsDegenerate`. -/
theorem isDegenerate_def (G : SimpleGraph V) (d : ℕ) :
    G.IsDegenerate d = ∃ ord : Fin (Nat.card V) ≃ V, G.IsDegeneracyOrdering d ord := rfl

/-- Logical characterization of `SimpleGraph.IsDegenerate`. -/
theorem isDegenerate_iff {G : SimpleGraph V} {d : ℕ} :
    G.IsDegenerate d ↔ ∃ ord : Fin (Nat.card V) ≃ V, G.IsDegeneracyOrdering d ord := Iff.rfl

/-- `G.IsDegenerate d` holds if and only if there exist `n : ℕ` and a `d`-degeneracy ordering
`ord : Fin n ≃ V`. -/
theorem isDegenerate_iff_exists_equiv_fin {G : SimpleGraph V} {d : ℕ} :
    G.IsDegenerate d ↔ ∃ (n : ℕ) (ord : Fin n ≃ V), G.IsDegeneracyOrdering d ord := by
  refine ⟨fun ⟨ord, hord⟩ ↦ ⟨Nat.card V, ord, hord⟩, fun ⟨n, ord, hord⟩ ↦ ?_⟩
  have hcard : Nat.card V = n := by simpa [Nat.card_fin] using (Nat.card_congr ord).symm
  let e : Fin (Nat.card V) ≃ V := (Fin.castOrderIso hcard).toEquiv.trans ord
  refine ⟨e, fun i ↦ ?_⟩
  have heq : ({j : Fin (Nat.card V) | j < i ∧ G.Adj (e j) (e i)} : Set (Fin (Nat.card V))) =
      (Fin.castOrderIso hcard).symm '' ({j : Fin n | j < Fin.castOrderIso hcard i ∧
        G.Adj (ord j) (ord (Fin.castOrderIso hcard i))} : Set (Fin n)) := by
    ext j
    refine ⟨fun hj ↦ ⟨Fin.castOrderIso hcard j,
      ⟨(Fin.castOrderIso hcard).lt_iff_lt.mpr hj.1, hj.2⟩, by simp⟩, ?_⟩
    rintro ⟨k, ⟨hklt, hkadj⟩, rfl⟩
    exact ⟨(Fin.castOrderIso hcard).lt_iff_lt.mp (by simpa using hklt), by simpa [e] using hkadj⟩
  rw [heq, Set.ncard_image_of_injective _ (Fin.castOrderIso hcard).symm.injective]
  exact hord (Fin.castOrderIso hcard i)

/-- `SimpleGraph.IsDegenerate` is monotone in the degeneracy bound `d`. -/
theorem IsDegenerate.mono {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (h : G.IsDegenerate d₁) (hle : d₁ ≤ d₂) : G.IsDegenerate d₂ :=
  let ⟨ord, hord⟩ := h; ⟨ord, hord.mono hle⟩

/-- Passing to a spanning subgraph preserves `SimpleGraph.IsDegenerate`. -/
theorem IsDegenerate.mono_graph {G H : SimpleGraph V} {d : ℕ}
    (h : G.IsDegenerate d) (hHG : H ≤ G) : H.IsDegenerate d :=
  let ⟨ord, hord⟩ := h; ⟨ord, hord.mono_graph hHG⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsDegenerate`. -/
theorem Iso.isDegenerate_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {d : ℕ} :
    G.IsDegenerate d ↔ H.IsDegenerate d := by
  rw [isDegenerate_iff_exists_equiv_fin, isDegenerate_iff_exists_equiv_fin]
  exact ⟨fun ⟨n, ord, hord⟩ ↦ ⟨n, ord.trans e.toEquiv, e.isDegeneracyOrdering_iff.mpr hord⟩,
    fun ⟨n, ord, hord⟩ ↦ ⟨n, ord.trans e.symm.toEquiv, e.symm.isDegeneracyOrdering_iff.mpr hord⟩⟩

/-- Every finite edgeless graph `⊥` is `d`-degenerate for every `d : ℕ`. -/
theorem isDegenerate_bot [Finite V] (d : ℕ) : (⊥ : SimpleGraph V).IsDegenerate d :=
  ⟨(Finite.equivFin V).symm, isDegeneracyOrdering_bot d _⟩

/-- Every graph on a subsingleton vertex type is `d`-degenerate for every `d : ℕ`. -/
theorem IsDegenerate.of_subsingleton [Subsingleton V] {G : SimpleGraph V} (d : ℕ) :
    G.IsDegenerate d :=
  ⟨(Finite.equivFin V).symm, IsDegeneracyOrdering.of_subsingleton d _⟩

/-- Edge bound for `d`-degenerate graphs: `#G.edgeFinset ≤ d * (Fintype.card V - 1)`. -/
theorem IsDegenerate.card_edgeFinset_le_mul_sub_one [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : ℕ} (h : G.IsDegenerate d) :
    #G.edgeFinset ≤ d * (Fintype.card V - 1) :=
  let ⟨_, hord⟩ := h; hord.card_edgeFinset_le_mul_sub_one

/-- Edge bound for `d`-degenerate graphs: `#G.edgeFinset ≤ d * Fintype.card V`. -/
theorem IsDegenerate.card_edgeFinset_le [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : ℕ} (h : G.IsDegenerate d) :
    #G.edgeFinset ≤ d * Fintype.card V :=
  let ⟨_, hord⟩ := h; hord.card_edgeFinset_le

end EarlierNeighbors

/-! ### Subgraph Degeneracy and Equivalence on Finite Graphs -/

section SubgraphDegeneracy

variable {V W : Type*}

/-- A simple graph `G` on an arbitrary vertex type `V` is *`d`-subgraph-degenerate* if every
nonempty finite subset `S ⊆ V` contains a vertex with at most `d` neighbors in `S`. -/
def IsSubgraphDegenerate (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ S : Set V, S.Finite → S.Nonempty → ∃ v ∈ S, {w ∈ S | G.Adj v w}.ncard ≤ d

/-- Definitional expansion of `SimpleGraph.IsSubgraphDegenerate`. -/
theorem isSubgraphDegenerate_def (G : SimpleGraph V) (d : ℕ) :
    G.IsSubgraphDegenerate d =
      ∀ S : Set V, S.Finite → S.Nonempty → ∃ v ∈ S, {w ∈ S | G.Adj v w}.ncard ≤ d := rfl

/-- Logical characterization of `SimpleGraph.IsSubgraphDegenerate`. -/
@[simp, grind =]
theorem isSubgraphDegenerate_iff {G : SimpleGraph V} {d : ℕ} :
    G.IsSubgraphDegenerate d ↔
      ∀ S : Set V, S.Finite → S.Nonempty → ∃ v ∈ S, {w ∈ S | G.Adj v w}.ncard ≤ d := Iff.rfl

private lemma ncard_induce_neighborSet_eq (G : SimpleGraph V) (S : Set V) (v : S) :
    ((G.induce S).neighborSet v).ncard = {w ∈ S | G.Adj v.1 w}.ncard := by
  have himg : Subtype.val '' (G.induce S).neighborSet v = {w ∈ S | G.Adj v.1 w} := by
    ext w
    exact ⟨fun ⟨⟨_, hu⟩, hadj, rfl⟩ ↦ ⟨hu, hadj⟩, fun ⟨hw, hadj⟩ ↦ ⟨⟨w, hw⟩, hadj, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Characterization of `SimpleGraph.IsSubgraphDegenerate` via degrees in induced subgraphs on
nonempty `Finset V`s. -/
theorem isSubgraphDegenerate_iff_forall_induce {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} :
    G.IsSubgraphDegenerate d ↔
      ∀ S : Finset V, S.Nonempty → ∃ v : (S : Set V), (G.induce (S : Set V)).degree v ≤ d := by
  constructor
  · intro h S hS
    obtain ⟨v, hv, hcard⟩ := h (S : Set V) S.finite_toSet hS
    exact ⟨⟨v, hv⟩, by rwa [← ncard_neighborSet, ncard_induce_neighborSet_eq]⟩
  · intro h S hSfin hSne
    classical
    obtain ⟨v, hv⟩ := h hSfin.toFinset (by simpa using hSne)
    rw [← ncard_neighborSet, ncard_induce_neighborSet_eq] at hv
    exact ⟨v.1, by simpa using v.2, by simpa using hv⟩

/-- Characterization of `SimpleGraph.IsSubgraphDegenerate` via `SimpleGraph.minDegree` of induced
subgraphs on nonempty `Finset V`s. -/
theorem isSubgraphDegenerate_iff_forall_induce_minDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} :
    G.IsSubgraphDegenerate d ↔
      ∀ S : Finset V, S.Nonempty → (G.induce (S : Set V)).minDegree ≤ d := by
  rw [isSubgraphDegenerate_iff_forall_induce]
  refine forall₂_congr fun S hS ↦ ?_
  have : Nonempty (S : Set V) := hS.coe_sort
  refine ⟨fun ⟨v, hv⟩ ↦ ((G.induce (S : Set V)).minDegree_le_degree v).trans hv, fun hmin ↦ ?_⟩
  obtain ⟨v, hv⟩ := (G.induce (S : Set V)).exists_minimal_degree_vertex
  exact ⟨v, hv ▸ hmin⟩

/-- `SimpleGraph.IsSubgraphDegenerate` is monotone in the degeneracy bound `d`. -/
theorem IsSubgraphDegenerate.mono {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (h : G.IsSubgraphDegenerate d₁) (hle : d₁ ≤ d₂) : G.IsSubgraphDegenerate d₂ := fun S hf hn ↦
  let ⟨v, hv, hc⟩ := h S hf hn; ⟨v, hv, hc.trans hle⟩

/-- Pulling back along any injective graph homomorphism preserves
`SimpleGraph.IsSubgraphDegenerate`. -/
theorem IsSubgraphDegenerate.of_hom_injective {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (f : H →g G) (hf : Function.Injective f) :
    H.IsSubgraphDegenerate d := by
  intro S hSfin hSne
  obtain ⟨_, ⟨v, hvS, rfl⟩, hcard⟩ := h (f '' S) (hSfin.image f) (hSne.image f)
  have hsub : f '' {w ∈ S | H.Adj v w} ⊆ {w ∈ f '' S | G.Adj (f v) w} := by
    rintro _ ⟨w, ⟨hwS, hadj⟩, rfl⟩
    exact ⟨⟨w, hwS, rfl⟩, f.map_adj hadj⟩
  refine ⟨v, hvS, ?_⟩
  calc {w ∈ S | H.Adj v w}.ncard
      = (f '' {w ∈ S | H.Adj v w}).ncard := (Set.ncard_image_of_injective _ hf).symm
    _ ≤ {w ∈ f '' S | G.Adj (f v) w}.ncard :=
        Set.ncard_le_ncard hsub ((hSfin.image f).subset fun _ hw ↦ hw.1)
    _ ≤ d := hcard

/-- Passing to a spanning subgraph preserves `SimpleGraph.IsSubgraphDegenerate`. -/
theorem IsSubgraphDegenerate.mono_graph {G H : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (hHG : H ≤ G) : H.IsSubgraphDegenerate d :=
  h.of_hom_injective (Hom.ofLE hHG) Function.injective_id

/-- Induced embeddings preserve `SimpleGraph.IsSubgraphDegenerate` contravariantly. -/
theorem IsSubgraphDegenerate.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (f : H ↪g G) : H.IsSubgraphDegenerate d :=
  h.of_hom_injective f.toHom f.injective

/-- Every induced subgraph of a `d`-subgraph-degenerate graph is `d`-subgraph-degenerate. -/
theorem IsSubgraphDegenerate.induce {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (T : Set V) : (G.induce T).IsSubgraphDegenerate d :=
  h.of_embedding (Embedding.induce T)

/-- Graph isomorphisms preserve `SimpleGraph.IsSubgraphDegenerate`. -/
theorem Iso.isSubgraphDegenerate_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {d : ℕ} :
    G.IsSubgraphDegenerate d ↔ H.IsSubgraphDegenerate d :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- The edgeless graph `⊥` is `d`-subgraph-degenerate for every `d : ℕ`. -/
theorem isSubgraphDegenerate_bot (d : ℕ) : (⊥ : SimpleGraph V).IsSubgraphDegenerate d :=
  fun _ _ ⟨v, hv⟩ ↦ ⟨v, hv, by simp⟩

/-- Every graph on a subsingleton vertex type is `d`-subgraph-degenerate for every `d : ℕ`. -/
theorem IsSubgraphDegenerate.of_subsingleton [Subsingleton V] {G : SimpleGraph V} (d : ℕ) :
    G.IsSubgraphDegenerate d := by
  intro S _ ⟨v, hv⟩
  have hempty : {w ∈ S | G.Adj v w} = ∅ := by ext w; simp [Subsingleton.elim v w]
  exact ⟨v, hv, by simp [hempty]⟩

/-- Every finite graph is `G.maxDegree`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_maxDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsSubgraphDegenerate G.maxDegree := by
  intro S _ ⟨v, hv⟩
  refine ⟨v, hv, ?_⟩
  calc {w ∈ S | G.Adj v w}.ncard
      ≤ (G.neighborSet v).ncard := Set.ncard_le_ncard (fun _ hw ↦ hw.2) (Set.toFinite _)
    _ = G.degree v := ncard_neighborSet G v
    _ ≤ G.maxDegree := G.degree_le_maxDegree v

/-- Any graph admitting a `d`-degeneracy ordering is `d`-subgraph-degenerate. -/
theorem IsDegeneracyOrdering.isSubgraphDegenerate {G : SimpleGraph V} {d n : ℕ}
    {ord : Fin n ≃ V} (h : G.IsDegeneracyOrdering d ord) : G.IsSubgraphDegenerate d := by
  intro S hSfin hSne
  classical
  let T : Finset (Fin n) := hSfin.toFinset.image ord.symm
  have hTne : T.Nonempty := (by simpa using hSne : hSfin.toFinset.Nonempty).image ord.symm
  let imax : Fin n := T.max' hTne
  obtain ⟨v, hvS', hv_eq⟩ := Finset.mem_image.mp (Finset.max'_mem T hTne)
  have hord_imax : ord imax = v := by
    have : ord (ord.symm v) = v := ord.apply_symm_apply v
    rwa [hv_eq] at this
  refine ⟨v, hSfin.mem_toFinset.mp hvS', ?_⟩
  have hsub : ord.symm '' {w ∈ S | G.Adj v w} ⊆
      {j : Fin n | j < imax ∧ G.Adj (ord j) (ord imax)} := by
    rintro _ ⟨w, ⟨hwS, hadj⟩, rfl⟩
    have hle : ord.symm w ≤ imax :=
      Finset.le_max' T _ (Finset.mem_image_of_mem ord.symm (hSfin.mem_toFinset.mpr hwS))
    have hne : ord.symm w ≠ imax := fun heq ↦ hadj.ne' (by simpa [hord_imax] using congrArg ord heq)
    exact ⟨lt_of_le_of_ne hle hne, by simpa [hord_imax] using hadj.symm⟩
  calc {w ∈ S | G.Adj v w}.ncard
      = (ord.symm '' {w ∈ S | G.Adj v w}).ncard :=
        (Set.ncard_image_of_injective _ ord.symm.injective).symm
    _ ≤ ({j : Fin n | j < imax ∧ G.Adj (ord j) (ord imax)} : Set (Fin n)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ d := h imax

/-- Every `d`-degenerate graph is `d`-subgraph-degenerate. -/
theorem IsDegenerate.isSubgraphDegenerate {G : SimpleGraph V} {d : ℕ}
    (h : G.IsDegenerate d) : G.IsSubgraphDegenerate d :=
  let ⟨_, hord⟩ := h; hord.isSubgraphDegenerate

private lemma exists_isDegeneracyOrdering_induce_finset {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ ord : Fin n ≃ (S : Set V), (G.induce (S : Set V)).IsDegeneracyOrdering d ord := by
  intro n
  induction n with
  | zero =>
    intro S hS
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS
    have : IsEmpty ((∅ : Finset V) : Set V) := by rw [Finset.coe_empty]; infer_instance
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) _, fun i ↦ i.elim0⟩
  | succ m ih =>
    intro S hS
    classical
    obtain ⟨v, hvS, hdeg⟩ := h (S : Set V) S.finite_toSet (Finset.card_pos.mp (by omega))
    have hvFin : v ∈ S := hvS
    let S' : Finset V := S.erase v
    obtain ⟨ord', hord'⟩ := ih S' (by rw [Finset.card_erase_of_mem hvFin, hS]; omega)
    let f : Fin (m + 1) → (S : Set V) :=
      Fin.lastCases ⟨v, hvFin⟩ fun k ↦ ⟨(ord' k).1, Finset.mem_of_mem_erase (ord' k).2⟩
    have hf_last : f (Fin.last m) = ⟨v, hvFin⟩ := Fin.lastCases_last
    have hf_cast : ∀ k : Fin m, (f k.castSucc).1 = (ord' k).1 := fun k ↦ by simp [f]
    have hf_inj : Function.Injective f := by
      refine Fin.lastCases ?_ (fun k₁ ↦ ?_)
      · refine Fin.lastCases (fun _ ↦ rfl) fun k₂ heq ↦ ?_
        exact ((Finset.mem_erase.mp (ord' k₂).2).1
          (by simpa [hf_last, hf_cast] using congrArg Subtype.val heq.symm)).elim
      · refine Fin.lastCases (fun heq ↦ ?_) fun k₂ heq ↦ ?_
        · exact ((Finset.mem_erase.mp (ord' k₁).2).1
            (by simpa [hf_last, hf_cast] using congrArg Subtype.val heq)).elim
        · exact congrArg Fin.castSucc <| ord'.injective <|
            Subtype.ext (by simpa [hf_cast] using congrArg Subtype.val heq)
    have hf_surj : Function.Surjective f := by
      rintro ⟨w, hwS⟩
      by_cases hwv : w = v
      · exact ⟨Fin.last m, by rw [hf_last]; exact Subtype.ext hwv.symm⟩
      · have hwS' : w ∈ S' := Finset.mem_erase.mpr ⟨hwv, hwS⟩
        refine ⟨Fin.castSucc (ord'.symm ⟨w, hwS'⟩), Subtype.ext ?_⟩
        rw [hf_cast]
        exact congrArg Subtype.val (ord'.apply_symm_apply ⟨w, hwS'⟩)
    let ord : Fin (m + 1) ≃ (S : Set V) := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have hord_last : (ord (Fin.last m)).1 = v := by change (f (Fin.last m)).1 = v; rw [hf_last]
    have hord_cast : ∀ k : Fin m, (ord k.castSucc).1 = (ord' k).1 := hf_cast
    refine ⟨ord, Fin.lastCases ?_ (fun k ↦ ?_)⟩
    · have hsub :
          (fun j : Fin (m + 1) ↦ (ord j).1) ''
            ({j : Fin (m + 1) | j < Fin.last m ∧
              (G.induce (S : Set V)).Adj (ord j) (ord (Fin.last m))} : Set (Fin (m + 1))) ⊆
          {w ∈ (S : Set V) | G.Adj v w} := by
        rintro _ ⟨j, ⟨_, hadj⟩, rfl⟩
        exact ⟨(ord j).2, (hord_last ▸ hadj : G.Adj (ord j).1 v).symm⟩
      calc ({j : Fin (m + 1) | j < Fin.last m ∧
              (G.induce (S : Set V)).Adj (ord j) (ord (Fin.last m))} : Set (Fin (m + 1))).ncard
          = ((fun j : Fin (m + 1) ↦ (ord j).1) ''
              ({j : Fin (m + 1) | j < Fin.last m ∧
                (G.induce (S : Set V)).Adj (ord j) (ord (Fin.last m))} : Set (Fin (m + 1)))).ncard
            := (Set.ncard_image_of_injective _ (Subtype.val_injective.comp ord.injective)).symm
        _ ≤ {w ∈ (S : Set V) | G.Adj v w}.ncard :=
            Set.ncard_le_ncard hsub (S.finite_toSet.subset fun _ hw ↦ hw.1)
        _ ≤ d := hdeg
    · have heq :
          ({j : Fin (m + 1) | j < Fin.castSucc k ∧
              (G.induce (S : Set V)).Adj (ord j) (ord (Fin.castSucc k))} : Set (Fin (m + 1))) =
            Fin.castSucc ''
              ({j : Fin m | j < k ∧
                (G.induce (S' : Set V)).Adj (ord' j) (ord' k)} : Set (Fin m)) := by
        ext j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Set.mem_ofPred_eq, Set.mem_image, Fin.castSucc_ne_last, and_false,
            exists_false, iff_false, not_and]
          exact fun hlt _ ↦ (not_lt_of_ge (Fin.le_last k.castSucc)) hlt
        · refine ⟨fun ⟨hjlt, hadj⟩ ↦ ⟨j', ⟨Fin.castSucc_lt_castSucc_iff.mp hjlt, ?_⟩, rfl⟩, ?_⟩
          · change G.Adj (ord' j').1 (ord' k).1
            rw [← hord_cast j', ← hord_cast k]; exact hadj
          · rintro ⟨j'', ⟨hjlt, hadj⟩, heq'⟩
            obtain rfl : j'' = j' := Fin.castSucc_injective m heq'
            refine ⟨Fin.castSucc_lt_castSucc_iff.mpr hjlt, ?_⟩
            change G.Adj (ord j''.castSucc).1 (ord k.castSucc).1
            rw [hord_cast j'', hord_cast k]; exact hadj
      rw [heq, Set.ncard_image_of_injective _ (Fin.castSucc_injective m)]
      exact hord' k

/-- On a finite vertex type, every `d`-subgraph-degenerate graph admits a `d`-degeneracy
ordering. -/
theorem IsSubgraphDegenerate.isDegenerate [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) : G.IsDegenerate d := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨ord, hord⟩ :=
    exists_isDegeneracyOrdering_induce_finset h (Fintype.card V) Finset.univ Finset.card_univ
  rw [isDegenerate_iff_exists_equiv_fin]
  have hiso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G := by
    rw [Finset.coe_univ]; exact G.induceUnivIso
  exact ⟨Fintype.card V, ord.trans hiso.toEquiv, hiso.isDegeneracyOrdering_iff.mpr hord⟩

/-- On a finite vertex type, `d`-subgraph-degeneracy is equivalent to `d`-degeneracy. -/
theorem isSubgraphDegenerate_iff_isDegenerate [Finite V] {G : SimpleGraph V} {d : ℕ} :
    G.IsSubgraphDegenerate d ↔ G.IsDegenerate d :=
  ⟨IsSubgraphDegenerate.isDegenerate, IsDegenerate.isSubgraphDegenerate⟩

/-- Induced-subgraph edge bound for `d`-subgraph-degenerate graphs: every finite induced subgraph
on `S : Finset V` has at most `d * (S.card - 1)` edges. -/
theorem IsSubgraphDegenerate.card_edgeFinset_induce_le_mul_sub_one {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (S : Finset V) [Fintype (G.induce (S : Set V)).edgeSet] :
    #(G.induce (S : Set V)).edgeFinset ≤ d * (S.card - 1) := by
  simpa [Fintype.card_coe] using (h.induce (S : Set V)).isDegenerate.card_edgeFinset_le_mul_sub_one

/-- Induced-subgraph edge bound for `d`-subgraph-degenerate graphs: every finite induced subgraph
on `S : Finset V` has at most `d * S.card` edges. -/
theorem IsSubgraphDegenerate.card_edgeFinset_induce_le {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (S : Finset V) [Fintype (G.induce (S : Set V)).edgeSet] :
    #(G.induce (S : Set V)).edgeFinset ≤ d * S.card :=
  (h.card_edgeFinset_induce_le_mul_sub_one S).trans (Nat.mul_le_mul_left d (Nat.sub_le _ _))

end SubgraphDegeneracy

section Greedy

variable {V : Type*}


/-- Greedy coloring along a `d`-degeneracy ordering: any graph admitting a `d`-degeneracy ordering
is `(d + 1)`-colorable. -/
theorem IsDegeneracyOrdering.colorable {d n : ℕ} {G : SimpleGraph V} {ord : Fin n ≃ V}
    (h : G.IsDegeneracyOrdering d ord) : G.Colorable (d + 1) := by
  induction n generalizing V with
  | zero =>
    have : IsEmpty V := ord.symm.isEmpty
    exact Colorable.of_isEmpty (d + 1)
  | succ m ih =>
    classical
    let v_last : V := ord (Fin.last m)
    let S : Set V := {w : V | w ≠ v_last}
    let f : Fin m → S := fun k ↦
      ⟨ord k.castSucc, fun heq ↦ Fin.castSucc_ne_last k (ord.injective heq)⟩
    have hf_inj : Function.Injective f := fun _ _ heq ↦
      Fin.castSucc_injective m (ord.injective (congrArg Subtype.val heq))
    have hf_surj : Function.Surjective f := by
      rintro ⟨w, hw⟩
      have hne : ord.symm w ≠ Fin.last m := fun heq ↦ hw (by simp [v_last, ← heq])
      exact ⟨(ord.symm w).castPred hne, Subtype.ext (by simp [f])⟩
    let ord' : Fin m ≃ S := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have hord'_val : ∀ k : Fin m, (ord' k).1 = ord k.castSucc := fun _ ↦ rfl
    have hord' : (G.induce S).IsDegeneracyOrdering d ord' := by
      intro k
      have hsub :
          Fin.castSucc '' ({j : Fin m | j < k ∧
            (G.induce S).Adj (ord' j) (ord' k)} : Set (Fin m)) ⊆
          {j : Fin (m + 1) | j < k.castSucc ∧ G.Adj (ord j) (ord k.castSucc)} := by
        rintro _ ⟨_, ⟨hjlt, hadj⟩, rfl⟩
        exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hjlt, hadj⟩
      calc ({j : Fin m | j < k ∧ (G.induce S).Adj (ord' j) (ord' k)} : Set (Fin m)).ncard
          = (Fin.castSucc '' ({j : Fin m | j < k ∧
              (G.induce S).Adj (ord' j) (ord' k)} : Set (Fin m))).ncard :=
            (Set.ncard_image_of_injective _ (Fin.castSucc_injective m)).symm
        _ ≤ ({j : Fin (m + 1) | j < k.castSucc ∧
              G.Adj (ord j) (ord k.castSucc)} : Set (Fin (m + 1))).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ d := h k.castSucc
    obtain ⟨C'⟩ := ih hord'
    let nbrs : Finset (Fin m) := Finset.univ.filter fun k ↦ G.Adj (ord k.castSucc) v_last
    have hnbrs_le : #nbrs ≤ d := by
      have hsub : nbrs.image Fin.castSucc ⊆ G.earlierNeighborFinset ord (Fin.last m) := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        exact mem_earlierNeighborFinset.mpr ⟨Fin.castSucc_lt_last k, (Finset.mem_filter.mp hk).2⟩
      calc #nbrs = #(nbrs.image Fin.castSucc) :=
            (Finset.card_image_of_injective _ (Fin.castSucc_injective m)).symm
        _ ≤ #(G.earlierNeighborFinset ord (Fin.last m)) := Finset.card_le_card hsub
        _ ≤ d := isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp h (Fin.last m)
    let used : Finset (Fin (d + 1)) := nbrs.image fun k ↦ C' (ord' k)
    have hlt : #used < #(Finset.univ : Finset (Fin (d + 1))) := by
      calc #used ≤ #nbrs := Finset.card_image_le
        _ ≤ d := hnbrs_le
        _ < d + 1 := Nat.lt_succ_self d
        _ = #(Finset.univ : Finset (Fin (d + 1))) := by simp
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have havoid : ∀ {x : V} (hx : x ≠ v_last), G.Adj x v_last → C' ⟨x, hx⟩ ≠ c₀ := by
      intro x hx hadj hcol
      let k : Fin m := ord'.symm ⟨x, hx⟩
      have hxk : ord k.castSucc = x := by
        rw [← hord'_val k]; exact congrArg Subtype.val (ord'.apply_symm_apply ⟨x, hx⟩)
      have hk_mem : k ∈ nbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk.symm ▸ hadj⟩
      exact hc₀ (Finset.mem_image.mpr ⟨k, hk_mem, by simpa [k] using hcol⟩)
    refine ⟨Coloring.mk (fun v ↦ if hv : v = v_last then c₀ else C' ⟨v, hv⟩) ?_⟩
    intro u w hadj
    by_cases hu : u = v_last <;> by_cases hw : w = v_last
    · subst hu; subst hw; exact (G.loopless.irrefl _ hadj).elim
    · simp only [hu, hw, ↓reduceDIte]; exact (havoid hw (hu ▸ hadj).symm).symm
    · simp only [hu, hw, ↓reduceDIte]; exact havoid hu (hw ▸ hadj)
    · simp only [hu, hw, ↓reduceDIte]; exact C'.valid hadj

/-- Every `d`-degenerate graph is `(d + 1)`-colorable. -/
theorem IsDegenerate.colorable_of_finite {G : SimpleGraph V} {d : ℕ}
    (h : G.IsDegenerate d) : G.Colorable (d + 1) :=
  let ⟨_, hord⟩ := h; hord.colorable

/-- Every finite `d`-subgraph-degenerate graph is `(d + 1)`-colorable. -/
theorem IsSubgraphDegenerate.colorable_of_finite [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) : G.Colorable (d + 1) :=
  h.isDegenerate.colorable_of_finite


end Greedy

section Helpers

variable {V : Type*}

private lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w hadj q ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

private lemma degree_induce_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [Fintype S] (v : S) :
    (G.induce S).degree v ≤ G.degree v.1 := by
  classical
  refine Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ Finset.mem_coe.mpr
    ((mem_neighborFinset G v.1 w.1).mpr ((mem_neighborFinset (G.induce S) v w).mp hw)))
    (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma degree_induce_eq_of_neighbors_mem [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] (v : S) (h : ∀ w, G.Adj v.1 w → w ∈ S) :
    (G.induce S).degree v = G.degree v.1 := by
  classical
  refine le_antisymm (degree_induce_le v)
    (Finset.card_le_card_of_injOn (fun w ↦ if hw : w ∈ S then ⟨w, hw⟩ else v) ?_ ?_)
  · intro w hw
    have hadj : G.Adj v.1 w := (mem_neighborFinset G v.1 w).mp hw
    have hwS : w ∈ S := h w hadj
    simp only [hwS, ↓reduceDIte]
    exact Finset.mem_coe.mpr ((mem_neighborFinset (G.induce S) v ⟨w, hwS⟩).mpr hadj)
  · intro w₁ hw₁ w₂ hw₂ heq
    have hw₁S : w₁ ∈ S := h w₁ ((mem_neighborFinset G v.1 w₁).mp hw₁)
    have hw₂S : w₂ ∈ S := h w₂ ((mem_neighborFinset G v.1 w₂).mp hw₂)
    simp only [hw₁S, hw₂S, ↓reduceDIte] at heq
    exact congrArg Subtype.val heq

private lemma cliqueFree_induce {G : SimpleGraph V} {m : ℕ} (h : G.CliqueFree m) (S : Set V) :
    (G.induce S).CliqueFree m := by
  intro s hs
  refine h (s.map ⟨Subtype.val, Subtype.val_injective⟩) ⟨?_, by simpa using hs.2⟩
  rintro _ ha _ hb hab
  obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hb
  exact hs.1 ha' hb' (fun hEq ↦ hab (congrArg Subtype.val hEq))

private lemma card_subtype_lt_of_notMem [Fintype V] {S : Set V} [Fintype S] {w : V} (hw : w ∉ S) :
    Fintype.card S < Fintype.card V := by
  classical
  rw [← Set.toFinset_card, ← Finset.card_univ]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, fun h ↦ hw (Set.mem_toFinset.mp (h ▸ Finset.mem_univ w))⟩)

end Helpers

/-! ### Connected Non-Regular Degeneracy Coloring -/

section NonRegular

variable {V : Type*}

/-- Every finite connected graph with maximum degree at most `k` and at least one vertex of degree
strictly less than `k` is `(k - 1)`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_of_connected_of_exists_degree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ k)
    (hlt : ∃ v, G.degree v < k) : G.IsSubgraphDegenerate (k - 1) := by
  obtain ⟨v₀, hv₀⟩ := hlt
  intro S _ hSne
  by_cases hv₀S : v₀ ∈ S
  · refine ⟨v₀, hv₀S, ?_⟩
    calc {w ∈ S | G.Adj v₀ w}.ncard
        ≤ (G.neighborSet v₀).ncard := Set.ncard_le_ncard (fun _ hw ↦ hw.2) (Set.toFinite _)
      _ = G.degree v₀ := ncard_neighborSet G v₀
      _ ≤ k - 1 := Nat.le_sub_one_of_lt hv₀
  · obtain ⟨u, huS⟩ := hSne
    obtain ⟨p⟩ := hconn u v₀
    obtain ⟨x, hxS, y, hyS, hxy⟩ := exists_adj_mem_notMem_of_walk p huS hv₀S
    refine ⟨x, hxS, ?_⟩
    have hlt' : {w ∈ S | G.Adj x w}.ncard < (G.neighborSet x).ncard :=
      Set.ncard_lt_ncard ⟨fun _ hw ↦ hw.2, fun hsub ↦ hyS (hsub hxy).1⟩ (Set.toFinite _)
    rw [ncard_neighborSet G x] at hlt'
    exact Nat.le_sub_one_of_lt (lt_of_lt_of_le hlt' (hdeg x))

/-- Every finite connected graph with maximum degree at most `k` and at least one vertex of degree
strictly less than `k` is `k`-colorable. -/
theorem colorable_of_connected_of_exists_degree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ k)
    (hlt : ∃ v, G.degree v < k) : G.Colorable k := by
  have ⟨_, hv₀⟩ := hlt
  have hk : k - 1 + 1 = k := by omega
  rw [← hk]
  exact (isSubgraphDegenerate_of_connected_of_exists_degree_lt hconn hdeg hlt).colorable_of_finite

end NonRegular

section Brooks

variable {V : Type*}

/-- Predicate on a vertex list `L` asserting that every entry `v ≠ r` has a neighbor appearing
strictly later in `L`. -/
private def HasLaterNeighbor (G : SimpleGraph V) (r : V) : List V → Prop
  | [] => True
  | v :: tail => (v = r ∨ ∃ w ∈ tail, G.Adj v w) ∧ HasLaterNeighbor G r tail

private lemma exists_hasLaterNeighbor_list [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (r : V) :
    ∃ L : List V, L.Nodup ∧ (∀ v : V, v ∈ L) ∧ HasLaterNeighbor G r L := by
  have : Fintype V := Fintype.ofFinite V
  classical
  have hgrow : ∀ (n : ℕ) (L : List V), Fintype.card V - L.length = n →
      L.Nodup → r ∈ L → HasLaterNeighbor G r L →
      ∃ L' : List V, L'.Nodup ∧ (∀ v : V, v ∈ L') ∧ HasLaterNeighbor G r L' := by
    intro n
    induction n with
    | zero =>
      intro L hlen hnd _ hhl
      refine ⟨L, hnd, fun v ↦ ?_, hhl⟩
      have hcard : L.toFinset.card = Fintype.card V := by
        rw [List.toFinset_card_of_nodup hnd]
        have hle : L.length ≤ Fintype.card V := by
          simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_univ L.toFinset
        omega
      exact List.mem_toFinset.mp ((Finset.eq_univ_of_card _ hcard) ▸ Finset.mem_univ v)
    | succ m ih =>
      intro L hlen hnd hrL hhl
      have hlt : L.toFinset.card < Fintype.card V := by
        rw [List.toFinset_card_of_nodup hnd]; omega
      obtain ⟨w, hw⟩ : ∃ w : V, w ∉ L := by
        by_contra hall; push Not at hall
        have huniv : L.toFinset = Finset.univ :=
          Finset.eq_univ_iff_forall.mpr fun v ↦ List.mem_toFinset.mpr (hall v)
        rw [huniv, Finset.card_univ] at hlt; omega
      obtain ⟨p⟩ := hconn r w
      obtain ⟨a, haL, b, hbL, hab⟩ := exists_adj_mem_notMem_of_walk (S := {u | u ∈ L}) p hrL hw
      exact ih (b :: L) (by simp only [List.length_cons]; omega)
        (List.nodup_cons.mpr ⟨hbL, hnd⟩) (List.mem_cons_of_mem b hrL)
        ⟨Or.inr ⟨a, haL, hab.symm⟩, hhl⟩
  exact hgrow (Fintype.card V - 1) [r] rfl (List.nodup_singleton r) (List.mem_singleton_self r)
    ⟨Or.inl rfl, trivial⟩

private lemma extend_cherry_coloring [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v, G.degree v ≤ k) {r x y : V} (hrx : G.Adj r x) (hry : G.Adj r y) (hxy_ne : x ≠ y) :
    ∀ (M : List V) (S : Finset V), M.Nodup → HasLaterNeighbor G r M →
      (∀ v : V, v ∈ M ↔ v ∉ S) → ∀ (hxS : x ∈ S) (hyS : y ∈ S),
      (∃ C : (G.induce (S : Set V)).Coloring (Fin k), C ⟨x, hxS⟩ = C ⟨y, hyS⟩) →
      G.Colorable k := by
  classical
  intro M
  induction M with
  | nil =>
    intro S _ _ hpart _ _ ⟨C, _⟩
    have hS : ∀ v : V, v ∈ S := fun v ↦ by simpa using (hpart v).not_left
    exact ⟨Coloring.mk (fun v ↦ C ⟨v, hS v⟩) fun h ↦ C.valid h⟩
  | cons v tail ih =>
    intro S hnd hhl hpart hxS hyS ⟨C, hCxy⟩
    have hv_notS : v ∉ S := (hpart v).mp List.mem_cons_self
    let nbrS : Finset V := (G.neighborFinset v).filter (· ∈ S)
    let used : Finset (Fin k) := nbrS.attach.image fun u ↦ C ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
    have hused_lt : #used < k := by
      rcases hhl.1 with hvr | ⟨w, hw_tail, hvw⟩
      · have hx_nbr : x ∈ nbrS :=
          Finset.mem_filter.mpr ⟨(mem_neighborFinset G v x).mpr (hvr ▸ hrx), hxS⟩
        have hy_nbr : y ∈ nbrS :=
          Finset.mem_filter.mpr ⟨(mem_neighborFinset G v y).mpr (hvr ▸ hry), hyS⟩
        have hsub : used ⊆ (nbrS.erase y).attach.image fun u ↦
            C ⟨u.1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase u.2)).2⟩ := by
          intro c hc
          obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp hc
          by_cases huy : u = y
          · subst huy
            exact Finset.mem_image.mpr ⟨⟨x, Finset.mem_erase.mpr ⟨hxy_ne, hx_nbr⟩⟩,
              Finset.mem_attach _ _, hCxy⟩
          · exact Finset.mem_image.mpr ⟨⟨u, Finset.mem_erase.mpr ⟨huy, hu⟩⟩,
              Finset.mem_attach _ _, rfl⟩
        calc #used ≤ #((nbrS.erase y).attach.image fun u ↦
                C ⟨u.1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase u.2)).2⟩) :=
              Finset.card_le_card hsub
          _ ≤ #(nbrS.erase y).attach := Finset.card_image_le
          _ = #(nbrS.erase y) := Finset.card_attach
          _ = #nbrS - 1 := Finset.card_erase_of_mem hy_nbr
          _ ≤ G.degree v - 1 := Nat.sub_le_sub_right
              (by rw [← card_neighborFinset_eq_degree]
                  exact Finset.card_le_card (Finset.filter_subset _ _)) 1
          _ < k := by have := hdeg v; omega
      · have hw_notS : w ∉ S := (hpart w).mp (List.mem_cons_of_mem v hw_tail)
        have hss : nbrS ⊂ G.neighborFinset v := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq ↦
            hw_notS (Finset.mem_filter.mp (heq.symm ▸ (mem_neighborFinset G v w).mpr hvw)).2⟩
        calc #used ≤ #nbrS.attach := Finset.card_image_le
          _ = #nbrS := Finset.card_attach
          _ < #(G.neighborFinset v) := Finset.card_lt_card hss
          _ = G.degree v := card_neighborFinset_eq_degree G v
          _ ≤ k := hdeg v
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card (by simpa using hused_lt :
      #used < #(Finset.univ : Finset (Fin k)))
    have havoid : ∀ u (huS : u ∈ S), G.Adj v u → C ⟨u, huS⟩ ≠ c₀ := fun u huS hvu hEq ↦
      hc₀ (Finset.mem_image.mpr ⟨⟨u, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset G v u).mpr hvu, huS⟩⟩, Finset.mem_attach _ _, hEq⟩)
    let S' : Finset V := insert v S
    let C' : (G.induce (S' : Set V)).Coloring (Fin k) :=
      Coloring.mk (fun u ↦ if h : u.1 = v then c₀ else
        C ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩) <| by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
        have hab' : G.Adj a b := hab
        by_cases hav : a = v <;> by_cases hbv : b = v
        · exact (hab'.ne (hav.trans hbv.symm)).elim
        · simp only [hav, hbv, ↓reduceDIte]
          exact (havoid b ((Finset.mem_insert.mp hb).resolve_left hbv) (hav ▸ hab')).symm
        · simp only [hav, hbv, ↓reduceDIte]
          exact havoid a ((Finset.mem_insert.mp ha).resolve_left hav) (hbv ▸ hab'.symm)
        · simp only [hav, hbv, ↓reduceDIte]; exact C.valid hab'
    have hC'xy : C' ⟨x, Finset.mem_insert_of_mem hxS⟩ = C' ⟨y, Finset.mem_insert_of_mem hyS⟩ := by
      have hxv : x ≠ v := fun h ↦ hv_notS (h ▸ hxS)
      have hyv : y ≠ v := fun h ↦ hv_notS (h ▸ hyS)
      change (if h : x = v then c₀ else C ⟨x, _⟩) = (if h : y = v then c₀ else C ⟨y, _⟩)
      simp only [hxv, hyv, ↓reduceDIte]; exact hCxy
    refine ih S' (List.nodup_cons.mp hnd).2 hhl.2 (fun u ↦ ?_)
      (Finset.mem_insert_of_mem hxS) (Finset.mem_insert_of_mem hyS) ⟨C', hC'xy⟩
    have := hpart u
    have hv_nt : v ∉ tail := (List.nodup_cons.mp hnd).1
    simp only [S', Finset.mem_insert, List.mem_cons, not_or] at this ⊢
    exact ⟨fun hu ↦ ⟨fun h ↦ hv_nt (h ▸ hu), this.mp (Or.inr hu)⟩,
      fun ⟨hne, huS⟩ ↦ (this.mpr huS).resolve_left hne⟩

private lemma colorable_of_cherry [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ k) {r x y : V}
    (hrx : G.Adj r x) (hry : G.Adj r y) (hxy_ne : x ≠ y) (hxy_nadj : ¬ G.Adj x y)
    (hconn : (G.induce ({x, y}ᶜ : Set V)).Connected) : G.Colorable k := by
  classical
  have hr_mem : r ∈ ({x, y}ᶜ : Set V) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hrx.ne, hry.ne⟩
  obtain ⟨Lsub, hLsub_nd, hLsub_all, hLsub_hl⟩ := exists_hasLaterNeighbor_list hconn ⟨r, hr_mem⟩
  let L : List V := Lsub.map Subtype.val
  have hL_hl : HasLaterNeighbor G r L := by
    clear hLsub_all
    induction Lsub with
    | nil => trivial
    | cons a tail ih =>
      rcases hLsub_hl with ⟨ha, htail⟩
      refine ⟨?_, ih (List.nodup_cons.mp hLsub_nd).2 htail⟩
      rcases ha with rfl | ⟨w, hw, hadj⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨w.1, List.mem_map_of_mem hw, hadj⟩
  let S₀ : Finset V := {x, y}
  let C₀ : (G.induce (S₀ : Set V)).Coloring (Fin k) :=
    Coloring.mk (fun _ ↦ ⟨0, hk⟩) <| by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hab' : G.Adj a b := hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (hab'.ne rfl).elim
      · rw [Finset.mem_singleton.mp hb'] at hab'; exact (hxy_nadj hab').elim
      · rw [Finset.mem_singleton.mp ha'] at hab'; exact (hxy_nadj hab'.symm).elim
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab'
        exact (hab'.ne rfl).elim
  refine extend_cherry_coloring hdeg hrx hry hxy_ne L S₀
    (hLsub_nd.map Subtype.val_injective) hL_hl (fun v ↦ ?_)
    (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    ⟨C₀, rfl⟩
  simp only [L, S₀, List.mem_map, Subtype.exists, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun ⟨w, hw, _, hEq⟩ ↦ hEq ▸ hw, fun hv ↦ ⟨v, hv, hLsub_all ⟨v, by simpa using hv⟩, rfl⟩⟩

private lemma colorable_glue_at_vertex {G : SimpleGraph V} {k : ℕ} {v : V} {S₁ S₂ : Set V}
    (hv₁ : v ∈ S₁) (hv₂ : v ∈ S₂) (hcov : ∀ w, w ∈ S₁ ∨ w ∈ S₂)
    (hsep : ∀ a ∈ S₁, ∀ b ∈ S₂, G.Adj a b → a = v ∨ b = v)
    (hcol₁ : (G.induce S₁).Colorable k) (hcol₂ : (G.induce S₂).Colorable k) :
    G.Colorable k := by
  classical
  obtain ⟨C₁⟩ := hcol₁; obtain ⟨C₂⟩ := hcol₂
  let σ : Fin k ≃ Fin k := Equiv.swap (C₂ ⟨v, hv₂⟩) (C₁ ⟨v, hv₁⟩)
  let C₂' : (G.induce S₂).Coloring (Fin k) :=
    Coloring.mk (fun w ↦ σ (C₂ w)) fun h ↦ σ.injective.ne (C₂.valid h)
  have hagree : C₂' ⟨v, hv₂⟩ = C₁ ⟨v, hv₁⟩ := Equiv.swap_apply_left _ _
  refine ⟨Coloring.mk (fun w ↦ if hw : w ∈ S₁ then C₁ ⟨w, hw⟩ else
    C₂' ⟨w, (hcov w).resolve_left hw⟩) ?_⟩
  intro a b hab
  by_cases ha : a ∈ S₁ <;> by_cases hb : b ∈ S₁
  · simp only [ha, hb, ↓reduceDIte]; exact C₁.valid hab
  · simp only [ha, hb, ↓reduceDIte]
    rcases hsep a ha b ((hcov b).resolve_left hb) hab with rfl | rfl
    · rw [← hagree]; exact C₂'.valid hab
    · exact (hb hv₁).elim
  · simp only [ha, hb, ↓reduceDIte]
    rcases hsep b hb a ((hcov a).resolve_left ha) hab.symm with rfl | rfl
    · rw [← hagree]; exact C₂'.valid hab
    · exact (ha hv₁).elim
  · simp only [ha, hb, ↓reduceDIte]; exact C₂'.valid hab

/-- A proper connected component `S` of `H \ {c}` separated from the rest of `H` by the cut-vertex
`c`. -/
private structure IsCutComp {W : Type*} (H : SimpleGraph W) (c : W) (S : Finset W) : Prop where
  nonempty : S.Nonempty
  notMem : c ∉ S
  exists_outside : ∃ w : W, w ≠ c ∧ w ∉ S
  connected : (H.induce (S : Set W)).Connected
  boundary : ∀ a ∈ S, ∀ b : W, H.Adj a b → b = c ∨ b ∈ S

private lemma exists_isCutComp_of_not_connected [Finite V] {H : SimpleGraph V}
    {c w : V} (hwc : w ≠ c) (hnc : ¬ (H.induce ({c}ᶜ : Set V)).Connected) :
    ∃ S : Finset V, w ∈ S ∧ IsCutComp H c S := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let Hc := H.induce ({c}ᶜ : Set V)
  let comp : Hc.ConnectedComponent := Hc.connectedComponentMk ⟨w, hwc⟩
  let S : Finset V := Finset.univ.filter fun u ↦ ∃ hu : u ≠ c, (⟨u, hu⟩ : ({c}ᶜ : Set V)) ∈ comp
  have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwc, rfl⟩
  have hcS : c ∉ S := fun h ↦ let ⟨hc, _⟩ := (Finset.mem_filter.mp h).2; hc rfl
  have hex_out : ∃ z : V, z ≠ c ∧ z ∉ S := by
    by_contra hall; push Not at hall
    apply hnc
    have : Nonempty ({c}ᶜ : Set V) := ⟨⟨w, hwc⟩⟩
    exact Connected.mk fun a b ↦ ConnectedComponent.eq.mp
      ((Finset.mem_filter.mp (hall a.1 a.2)).2.2.trans
        (Finset.mem_filter.mp (hall b.1 b.2)).2.2.symm)
  have hS_conn : (H.induce (S : Set V)).Connected := by
    have : Nonempty (S : Set V) := ⟨⟨w, hwS⟩⟩
    refine Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_
    obtain ⟨ha_ne, ha_c⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hb_ne, hb_c⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨p⟩ : Hc.Reachable ⟨a, ha_ne⟩ ⟨b, hb_ne⟩ :=
      ConnectedComponent.eq.mp (ha_c.trans hb_c.symm)
    have hwalk : ∀ {x y : ({c}ᶜ : Set V)} (q : Hc.Walk x y) (hx : x ∈ comp),
        (H.induce (S : Set V)).Reachable
          ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2, hx⟩⟩
          ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2,
            (ConnectedComponent.eq.mpr ⟨q⟩).symm.trans hx⟩⟩ := by
      intro x y q
      induction q with
      | nil => intro _; exact Reachable.refl _
      | @cons u v z huv r ih =>
        intro hu
        have hv : v ∈ comp := (comp.mem_supp_congr_adj huv).mp hu
        have hadjS : (H.induce (S : Set V)).Adj
            ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, u.2, hu⟩⟩
            ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, v.2, hv⟩⟩ := huv
        exact Reachable.trans (Adj.reachable hadjS) (ih hv)
    exact hwalk p ha_c
  refine ⟨S, hwS, ⟨⟨w, hwS⟩, hcS, hex_out, hS_conn, fun a ha b hab ↦ ?_⟩⟩
  by_cases hbc : b = c
  · exact Or.inl hbc
  · obtain ⟨ha_ne, ha_c⟩ := (Finset.mem_filter.mp ha).2
    exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbc,
      (comp.mem_supp_congr_adj (show Hc.Adj ⟨a, ha_ne⟩ ⟨b, hbc⟩ from hab)).mp ha_c⟩)

private lemma not_cut_of_minimal_isCutComp [Finite V] {H : SimpleGraph V}
    (hHconn : H.Connected) {R : Finset V} {c : V} {S : Finset V}
    (hS : IsCutComp H c S) (hSR : S ⊆ R)
    (hmin : ∀ c' S', IsCutComp H c' S' → S' ⊆ R → #S ≤ #S')
    {x : V} (hxS : x ∈ S) : (H.induce ({x}ᶜ : Set V)).Connected := by
  have : Fintype V := Fintype.ofFinite V
  classical
  by_contra hnc
  have hcx : c ≠ x := fun h ↦ hS.notMem (h ▸ hxS)
  have hcompl_reach : ∀ (z : V) (hzS : z ∉ S),
      (H.induce ({x}ᶜ : Set V)).Reachable ⟨z, fun h ↦ hzS (h ▸ hxS)⟩ ⟨c, hcx⟩ := by
    intro z hzS
    obtain ⟨p⟩ := hHconn z c
    have haux : ∀ {a b : V}, H.Walk a b → ∀ (haS : a ∉ S), b = c →
        (H.induce ({x}ᶜ : Set V)).Reachable ⟨a, fun h ↦ haS (h ▸ hxS)⟩ ⟨c, hcx⟩ := by
      intro a b q
      induction q with
      | nil => intro _ rfl; exact Reachable.refl _
      | @cons u v w huv r ih =>
        intro huS hw
        by_cases hvS : v ∈ S
        · rcases hS.boundary v hvS u huv.symm with rfl | hu'
          · exact Reachable.refl _
          · exact (huS hu').elim
        · have hadjx : (H.induce ({x}ᶜ : Set V)).Adj
              ⟨u, fun h ↦ huS (h ▸ hxS)⟩ ⟨v, fun h ↦ hvS (h ▸ hxS)⟩ := huv
          exact Reachable.trans (Adj.reachable hadjx) (ih hvS hw)
    exact haux p hzS rfl
  obtain ⟨y, hyx, hy_not_reach⟩ : ∃ y : V, ∃ hyx : y ≠ x,
      ¬ (H.induce ({x}ᶜ : Set V)).Reachable ⟨y, hyx⟩ ⟨c, hcx⟩ := by
    by_contra hall; push Not at hall
    have : Nonempty ({x}ᶜ : Set V) := ⟨⟨c, hcx⟩⟩
    exact hnc (Connected.mk fun a b ↦ (hall a.1 a.2).trans (hall b.1 b.2).symm)
  obtain ⟨S', hyS', hS'⟩ := exists_isCutComp_of_not_connected hyx hnc
  have hS'_sub : S' ⊆ S.erase x := by
    intro u huS'
    have hux : u ≠ x := fun h ↦ hS'.notMem (h ▸ huS')
    refine Finset.mem_erase.mpr ⟨hux, ?_⟩
    by_contra huS
    obtain ⟨p⟩ := hS'.connected ⟨y, hyS'⟩ ⟨u, huS'⟩
    let hmap : H.induce (S' : Set V) →g H.induce ({x}ᶜ : Set V) :=
      { toFun := fun a ↦ ⟨a.1, fun h ↦ hS'.notMem (h ▸ a.2)⟩, map_rel' := id }
    have hyu : (H.induce ({x}ᶜ : Set V)).Reachable ⟨y, hyx⟩ ⟨u, hux⟩ :=
      ⟨(p.map hmap).copy rfl rfl⟩
    exact hy_not_reach (hyu.trans (hcompl_reach u huS))
  have hlt : #S' < #S := (Finset.card_le_card hS'_sub).trans_lt (Finset.card_erase_lt_of_mem hxS)
  have hge := hmin x S' hS' (hS'_sub.trans ((Finset.erase_subset x S).trans hSR))
  omega

private lemma exists_cherry_caseA [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hconn : G.Connected) (hreg : ∀ v, G.degree v = k)
    (hclique : G.CliqueFree (k + 1)) {u : V}
    (hH2 : ∀ w : ({u}ᶜ : Set V), ((G.induce ({u}ᶜ : Set V)).induce ({w}ᶜ)).Connected) :
    ∃ r x y : V, G.Adj r x ∧ G.Adj r y ∧ x ≠ y ∧ ¬ G.Adj x y ∧
      (G.induce ({x, y}ᶜ : Set V)).Connected := by
  classical
  have hex_nadj : ∃ w : V, w ≠ u ∧ ¬ G.Adj u w := by
    by_contra hall; push Not at hall
    have hcard : Fintype.card V = k + 1 := by
      have hsub : Finset.univ.erase u = G.neighborFinset u := by
        ext w; simp only [Finset.mem_erase, Finset.mem_univ, and_true, mem_neighborFinset]
        exact ⟨fun h ↦ hall w h, fun h ↦ h.ne'⟩
      have hc := congrArg Finset.card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        card_neighborFinset_eq_degree, hreg u] at hc
      have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
      omega
    refine hclique Finset.univ ⟨fun a _ b _ hab ↦ ?_, by rw [Finset.card_univ, hcard]⟩
    have hfull : G.neighborFinset a = Finset.univ.erase a :=
      Finset.eq_of_subset_of_card_le
        (fun z hz ↦ Finset.mem_erase.mpr
          ⟨((mem_neighborFinset G a z).mp hz).ne', Finset.mem_univ z⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
          card_neighborFinset_eq_degree, hreg a, hcard]; omega)
    exact (mem_neighborFinset G a b).mp
      (hfull.symm ▸ Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
  obtain ⟨w₀, hw₀_ne, hw₀_nadj⟩ := hex_nadj
  let A : Set V := insert u (G.neighborSet u)
  obtain ⟨p⟩ := hconn u w₀
  obtain ⟨r, hrA, w, hwA, hrw⟩ := exists_adj_mem_notMem_of_walk (S := A) p (Set.mem_insert u _)
    (by simp only [A, Set.mem_insert_iff, mem_neighborSet, not_or]; exact ⟨hw₀_ne, hw₀_nadj⟩)
  have hwu : w ≠ u := fun h ↦ hwA (h ▸ Set.mem_insert u _)
  have huw_nadj : ¬ G.Adj u w := fun h ↦ hwA (Set.mem_insert_of_mem u h)
  have hur : G.Adj u r := hrA.elim (fun h ↦ (huw_nadj (h ▸ hrw)).elim) id
  refine ⟨r, u, w, hur.symm, hrw, hwu.symm, huw_nadj, ?_⟩
  let iso : ((G.induce ({u}ᶜ : Set V)).induce ({(⟨w, hwu⟩ : ({u}ᶜ : Set V))}ᶜ)) ≃g
      G.induce ({u, w}ᶜ : Set V) :=
    { toFun := fun a ↦ ⟨a.1.1, by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨a.1.2, fun h ↦ a.2 (Subtype.ext h)⟩⟩
      invFun := fun a ↦ ⟨⟨a.1, fun h ↦ a.2 (Set.mem_insert_iff.mpr (Or.inl h))⟩,
        fun h ↦ a.2 (Set.mem_insert_iff.mpr (Or.inr (congrArg Subtype.val h)))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  exact iso.connected_iff.mp (hH2 ⟨w, hwu⟩)

private lemma exists_two_disjoint_minimal_cutComps [Fintype V] {H : SimpleGraph V}
    (hHconn : H.Connected) (hcard : 3 ≤ Fintype.card V)
    {c₀ : V} (hc₀ : ¬ (H.induce ({c₀}ᶜ : Set V)).Connected) :
    ∃ (c₁ c₂ : V) (S₁ S₂ : Finset V), IsCutComp H c₁ S₁ ∧ IsCutComp H c₂ S₂ ∧
      (∀ y ∈ S₂, y ≠ c₁ ∧ y ∉ S₁) ∧
      (∀ x ∈ S₁, (H.induce ({x}ᶜ : Set V)).Connected) ∧
      (∀ y ∈ S₂, (H.induce ({y}ᶜ : Set V)).Connected) := by
  classical
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, w₀ ≠ c₀ := by
    by_contra hall; push Not at hall
    have := Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm; omega
  obtain ⟨S₀, _, hS₀⟩ := exists_isCutComp_of_not_connected hw₀ hc₀
  have hex₁ : ∃ n, ∃ c S, IsCutComp H c S ∧ #S = n := ⟨#S₀, c₀, S₀, hS₀, rfl⟩
  obtain ⟨c₁, S₁, hS₁, hcard₁⟩ := Nat.find_spec hex₁
  have hmin₁ : ∀ c' S', IsCutComp H c' S' → S' ⊆ Finset.univ → #S₁ ≤ #S' := fun c' S' hS' _ ↦
    hcard₁ ▸ Nat.find_min' hex₁ ⟨c', S', hS', rfl⟩
  let R : Finset V := (insert c₁ S₁)ᶜ
  obtain ⟨w₁, hw₁_ne, hw₁_notS₁⟩ := hS₁.exists_outside
  have hnc₁ : ¬ (H.induce ({c₁}ᶜ : Set V)).Connected := by
    intro hc
    obtain ⟨a, haS₁⟩ := hS₁.nonempty
    obtain ⟨p⟩ := hc ⟨a, fun h ↦ hS₁.notMem (h ▸ haS₁)⟩ ⟨w₁, hw₁_ne⟩
    obtain ⟨x, hxS₁, y, hyS₁, hxy⟩ :=
      exists_adj_mem_notMem_of_walk (S := {z : ({c₁}ᶜ : Set V) | z.1 ∈ S₁}) p haS₁ hw₁_notS₁
    exact (hS₁.boundary x.1 hxS₁ y.1 hxy).elim y.2 hyS₁
  obtain ⟨S_out, hw₁_out, hS_out⟩ := exists_isCutComp_of_not_connected hw₁_ne hnc₁
  have hS_out_sub : S_out ⊆ R := by
    intro z hz
    rw [Finset.mem_compl, Finset.mem_insert, not_or]
    refine ⟨fun h ↦ hS_out.notMem (h ▸ hz), fun hzS₁ ↦ ?_⟩
    obtain ⟨p⟩ := hS_out.connected ⟨z, hz⟩ ⟨w₁, hw₁_out⟩
    obtain ⟨a, haS₁, b, hbS₁, hab⟩ :=
      exists_adj_mem_notMem_of_walk (S := {q : (S_out : Set V) | q.1 ∈ S₁}) p hzS₁ hw₁_notS₁
    exact (hS₁.boundary a.1 haS₁ b.1 hab).elim (fun h ↦ hS_out.notMem (h ▸ b.2)) hbS₁
  have hex₂ : ∃ n, ∃ c S, IsCutComp H c S ∧ S ⊆ R ∧ #S = n :=
    ⟨#S_out, c₁, S_out, hS_out, hS_out_sub, rfl⟩
  obtain ⟨c₂, S₂, hS₂, hS₂_sub, hcard₂⟩ := Nat.find_spec hex₂
  have hmin₂ : ∀ c' S', IsCutComp H c' S' → S' ⊆ R → #S₂ ≤ #S' := fun c' S' hS' hsub' ↦
    hcard₂ ▸ Nat.find_min' hex₂ ⟨c', S', hS', hsub', rfl⟩
  exact ⟨c₁, c₂, S₁, S₂, hS₁, hS₂,
    fun y hy ↦ by simpa only [Finset.mem_insert, not_or] using Finset.mem_compl.mp (hS₂_sub hy),
    fun x hx ↦ not_cut_of_minimal_isCutComp hHconn hS₁ (Finset.subset_univ S₁) hmin₁ hx,
    fun y hy ↦ not_cut_of_minimal_isCutComp hHconn hS₂ hS₂_sub hmin₂ hy⟩

private lemma connected_compl_pair_of_cutComp [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) {u : V} (hdeg_u : G.degree u = k)
    {c₁ x y : ({u}ᶜ : Set V)} {S₁ : Finset ({u}ᶜ : Set V)}
    (hS₁ : IsCutComp (G.induce ({u}ᶜ : Set V)) c₁ S₁)
    (hxS₁ : x ∈ S₁) (hyc₁ : y ≠ c₁) (hyS₁ : y ∉ S₁)
    (hHx : ((G.induce ({u}ᶜ : Set V)).induce ({x}ᶜ)).Connected)
    (hHy : ((G.induce ({u}ᶜ : Set V)).induce ({y}ᶜ)).Connected) :
    (G.induce ({x.1, y.1}ᶜ : Set V)).Connected := by
  classical
  have hmem_xy : ∀ {z : ({u}ᶜ : Set V)}, z ≠ x → z ≠ y → z.1 ∈ ({x.1, y.1}ᶜ : Set V) :=
    fun hzx hzy h ↦ h.elim (fun heq ↦ hzx (Subtype.ext heq)) (fun heq ↦ hzy (Subtype.ext heq))
  have hc₁_mem : c₁.1 ∈ ({x.1, y.1}ᶜ : Set V) :=
    hmem_xy (fun h ↦ hS₁.notMem (h ▸ hxS₁)) hyc₁.symm
  have hreach_H : ∀ (v : ({u}ᶜ : Set V)) (hv : v.1 ∈ ({x.1, y.1}ᶜ : Set V)),
      (G.induce ({x.1, y.1}ᶜ : Set V)).Reachable ⟨v.1, hv⟩ ⟨c₁.1, hc₁_mem⟩ := by
    intro v hv
    have hvx : v ≠ x := fun h ↦ hv (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h)))
    have hvy : v ≠ y := fun h ↦ hv (Set.mem_insert_iff.mpr (Or.inr (congrArg Subtype.val h)))
    by_cases hvS₁ : v ∈ S₁
    · obtain ⟨p⟩ := hHx ⟨v, hvx⟩ ⟨c₁, fun h ↦ hS₁.notMem (h ▸ hxS₁)⟩
      have haux : ∀ {a b : ({x}ᶜ : Set ({u}ᶜ : Set V))},
          ((G.induce ({u}ᶜ : Set V)).induce ({x}ᶜ)).Walk a b → ∀ (ha : a.1 ∈ S₁), b.1 ∉ S₁ →
          (G.induce ({x.1, y.1}ᶜ : Set V)).Reachable
            ⟨a.1.1, hmem_xy a.2 (fun h ↦ hyS₁ (h ▸ ha))⟩ ⟨c₁.1, hc₁_mem⟩ := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact (hb ha).elim
        | @cons a₁ a₂ b' ha₁₂ r ih =>
          intro ha₁ hb'
          by_cases ha₂ : a₂.1 ∈ S₁
          · have hadj : (G.induce ({x.1, y.1}ᶜ : Set V)).Adj
                ⟨a₁.1.1, hmem_xy a₁.2 (fun h ↦ hyS₁ (h ▸ ha₁))⟩
                ⟨a₂.1.1, hmem_xy a₂.2 (fun h ↦ hyS₁ (h ▸ ha₂))⟩ := ha₁₂
            exact Reachable.trans (Adj.reachable hadj) (ih ha₂ hb')
          · rcases hS₁.boundary a₁.1 ha₁ a₂.1 ha₁₂ with hc_eq | ha₂'
            · exact Adj.reachable (show G.Adj a₁.1.1 c₁.1 from hc_eq ▸ ha₁₂)
            · exact (ha₂ ha₂').elim
      exact haux p hvS₁ hS₁.notMem
    · obtain ⟨p⟩ := hHy ⟨v, hvy⟩ ⟨c₁, hyc₁.symm⟩
      have haux : ∀ {a b : ({y}ᶜ : Set ({u}ᶜ : Set V))},
          ((G.induce ({u}ᶜ : Set V)).induce ({y}ᶜ)).Walk a b → ∀ (ha : a.1 ∉ S₁), b.1 = c₁ →
          (G.induce ({x.1, y.1}ᶜ : Set V)).Reachable
            ⟨a.1.1, hmem_xy (fun h ↦ ha (h ▸ hxS₁)) a.2⟩ ⟨c₁.1, hc₁_mem⟩ := by
        intro a b q
        induction q with
        | nil => intro _ rfl; exact Reachable.refl _
        | @cons a₁ a₂ b' ha₁₂ r ih =>
          intro ha₁ hb'
          by_cases ha₂ : a₂.1 ∈ S₁
          · rcases hS₁.boundary a₂.1 ha₂ a₁.1 ha₁₂.symm with hc_eq | ha₁'
            · exact (by subst hc_eq; exact Reachable.refl _)
            · exact (ha₁ ha₁').elim
          · have hadj : (G.induce ({x.1, y.1}ᶜ : Set V)).Adj
                ⟨a₁.1.1, hmem_xy (fun h ↦ ha₁ (h ▸ hxS₁)) a₁.2⟩
                ⟨a₂.1.1, hmem_xy (fun h ↦ ha₂ (h ▸ hxS₁)) a₂.2⟩ := ha₁₂
            exact Reachable.trans (Adj.reachable hadj) (ih ha₂ hb')
      exact haux p hvS₁ rfl
  have hreach_all : ∀ z : ({x.1, y.1}ᶜ : Set V),
      (G.induce ({x.1, y.1}ᶜ : Set V)).Reachable z ⟨c₁.1, hc₁_mem⟩ := by
    intro z
    by_cases hzu : z.1 = u
    · have hnot_sub : ¬ G.neighborFinset u ⊆ ({x.1, y.1} : Finset V) := fun hsub ↦ by
        have hc := Finset.card_le_card hsub
        rw [card_neighborFinset_eq_degree, hdeg_u] at hc
        have : #({x.1, y.1} : Finset V) ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨w, hw_nbr, hw_not⟩ := Finset.not_subset.mp hnot_sub
      have huw : G.Adj u w := (mem_neighborFinset G u w).mp hw_nbr
      have hw_mem : w ∈ ({x.1, y.1}ᶜ : Set V) := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_compl_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff] using hw_not
      exact (Adj.reachable (show (G.induce ({x.1, y.1}ᶜ : Set V)).Adj z ⟨w, hw_mem⟩ from by
        change G.Adj z.1 w; rw [hzu]; exact huw)).trans (hreach_H ⟨w, huw.ne'⟩ hw_mem)
    · exact hreach_H ⟨z.1, hzu⟩ z.2
  have : Nonempty ({x.1, y.1}ᶜ : Set V) := ⟨⟨c₁.1, hc₁_mem⟩⟩
  exact Connected.mk fun a b ↦ (hreach_all a).trans (hreach_all b).symm

private lemma exists_cherry_of_twoConnected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) (hconn : G.Connected) (hreg : ∀ v, G.degree v = k)
    (hclique : G.CliqueFree (k + 1)) (h2conn : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) :
    ∃ r x y : V, G.Adj r x ∧ G.Adj r y ∧ x ≠ y ∧ ¬ G.Adj x y ∧
      (G.induce ({x, y}ᶜ : Set V)).Connected := by
  classical
  obtain ⟨u⟩ := hconn.nonempty
  let H := G.induce ({u}ᶜ : Set V)
  by_cases hH2 : ∀ w : ({u}ᶜ : Set V), (H.induce ({w}ᶜ)).Connected
  · exact exists_cherry_caseA hconn hreg hclique hH2
  · push Not at hH2
    obtain ⟨c₀, hc₀⟩ := hH2
    have hV_ge : 3 ≤ Fintype.card ({u}ᶜ : Set V) := by
      have hc := Finset.card_le_card (show G.neighborFinset u ⊆ Finset.univ.erase u from fun z hz ↦
        Finset.mem_erase.mpr ⟨((mem_neighborFinset G u z).mp hz).ne', Finset.mem_univ z⟩)
      rw [card_neighborFinset_eq_degree, hreg u, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ] at hc
      have hcompl : Fintype.card ({u}ᶜ : Set V) = Fintype.card V - 1 := by
        rw [← Set.toFinset_card, Set.toFinset_compl, Finset.card_compl, Set.toFinset_singleton,
          Finset.card_singleton]
      omega
    obtain ⟨c₁, c₂, S₁, S₂, hS₁, hS₂, hS₂_sub, hHx_all, hHy_all⟩ :=
      exists_two_disjoint_minimal_cutComps (h2conn u) hV_ge hc₀
    have hex_adj_u : ∀ (c : ({u}ᶜ : Set V)) (S : Finset ({u}ᶜ : Set V)),
        IsCutComp H c S → ∃ x ∈ S, G.Adj u x.1 := by
      intro c S hS
      by_contra hnone; push Not at hnone
      obtain ⟨a, haS⟩ := hS.nonempty
      have hac : a.1 ≠ c.1 := fun h ↦ hS.notMem (Subtype.ext h ▸ haS)
      have huc : u ≠ c.1 := fun h ↦ c.2 (h ▸ Set.mem_singleton u)
      obtain ⟨p⟩ := h2conn c.1 ⟨a.1, hac⟩ ⟨u, huc⟩
      let T : Set ({c.1}ᶜ : Set V) := {z | ∃ hz : z.1 ≠ u, (⟨z.1, hz⟩ : ({u}ᶜ : Set V)) ∈ S}
      obtain ⟨p₁, ⟨hp₁u, hp₁S⟩, p₂, hp₂T, hp₁₂⟩ :=
        exists_adj_mem_notMem_of_walk (S := T) p ⟨a.2, haS⟩ (fun ⟨h, _⟩ ↦ h rfl)
      have hp₁₂' : G.Adj p₁.1 p₂.1 := hp₁₂
      by_cases hp₂u : p₂.1 = u
      · rw [hp₂u] at hp₁₂'; exact hnone ⟨p₁.1, hp₁u⟩ hp₁S hp₁₂'.symm
      · rcases hS.boundary ⟨p₁.1, hp₁u⟩ hp₁S ⟨p₂.1, hp₂u⟩ hp₁₂' with heq | hmem
        · exact p₂.2 (congrArg Subtype.val heq)
        · exact hp₂T ⟨hp₂u, hmem⟩
    obtain ⟨x, hxS₁, hux⟩ := hex_adj_u c₁ S₁ hS₁
    obtain ⟨y, hyS₂, huy⟩ := hex_adj_u c₂ S₂ hS₂
    have hyR : y ≠ c₁ ∧ y ∉ S₁ := hS₂_sub y hyS₂
    exact ⟨u, x.1, y.1, hux, huy, fun h ↦ hyR.2 (Subtype.ext h ▸ hxS₁),
      fun h ↦ (hS₁.boundary x hxS₁ y h).elim hyR.1 hyR.2,
      connected_compl_pair_of_cutComp hk (hreg u) hS₁ hxS₁ hyR.1 hyR.2
        (hHx_all x hxS₁) (hHy_all y hyS₂)⟩

private lemma brooks_strong_ind {k : ℕ} (hk : 3 ≤ k) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → (∀ v, G.degree v ≤ k) → G.CliqueFree (k + 1) → G.Colorable k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G _ hn hdeg hclique
    classical
    by_cases hconn : G.Connected
    · by_cases hlt : ∃ v, G.degree v < k
      · exact colorable_of_connected_of_exists_degree_lt hconn hdeg hlt
      · push Not at hlt
        have hreg : ∀ v, G.degree v = k := fun v ↦ le_antisymm (hdeg v) (hlt v)
        by_cases h2conn : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected
        · obtain ⟨r, x, y, hrx, hry, hxy_ne, hxy_nadj, hxy_conn⟩ :=
            exists_cherry_of_twoConnected hk hconn hreg hclique h2conn
          exact colorable_of_cherry (by omega) hdeg hrx hry hxy_ne hxy_nadj hxy_conn
        · push Not at h2conn
          obtain ⟨v, hv_nc⟩ := h2conn
          obtain ⟨w, hw_nbr⟩ : (G.neighborFinset v).Nonempty :=
            Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree, hreg v]; omega)
          obtain ⟨S, hwS, hS⟩ :=
            exists_isCutComp_of_not_connected ((mem_neighborFinset G v w).mp hw_nbr).ne' hv_nc
          let S₁ : Set V := insert v (S : Set V); let S₂ : Set V := (S : Set V)ᶜ
          have hcard₁ : Fintype.card S₁ < n := by
            obtain ⟨z, hzv, hzS⟩ := hS.exists_outside
            exact hn ▸ card_subtype_lt_of_notMem (w := z) (fun hz ↦ hz.elim hzv hzS)
          have hcard₂ : Fintype.card S₂ < n :=
            hn ▸ card_subtype_lt_of_notMem (w := w) (by simp [S₂, hwS])
          refine colorable_glue_at_vertex (Set.mem_insert v _) hS.notMem
            (fun u ↦ by by_cases hu : u ∈ S <;> simp [S₂, hu])
            (fun a ha b hb hab ↦ ha.elim Or.inl fun haS ↦
              (hS.boundary a haS b hab).elim Or.inr fun hbS ↦ (hb hbS).elim)
            (ih _ hcard₁ (G.induce S₁) rfl
              (fun x ↦ (degree_induce_le x).trans (hdeg x.1)) (cliqueFree_induce hclique S₁))
            (ih _ hcard₂ (G.induce S₂) rfl
              (fun x ↦ (degree_induce_le x).trans (hdeg x.1)) (cliqueFree_induce hclique S₂))
    · cases isEmpty_or_nonempty V with
      | inl _ => exact Colorable.of_isEmpty k
      | inr _ =>
        rw [colorable_iff_forall_connectedComponent]
        intro C
        change (G.induce C.supp).Colorable k
        have hlt_card : Fintype.card C.supp < n := by
          obtain ⟨w, hw⟩ : ∃ w : V, w ∉ C.supp := by
            by_contra hall; push Not at hall
            exact hconn (Connected.mk fun a b ↦
              ConnectedComponent.eq.mp ((hall a).trans (hall b).symm))
          exact hn ▸ card_subtype_lt_of_notMem hw
        exact ih _ hlt_card (G.induce C.supp) rfl
          (fun x ↦ (degree_induce_le x).trans (hdeg x.1)) (cliqueFree_induce hclique C.supp)

/-- **Brooks' Theorem**: Every finite simple graph with `∀ v, G.degree v ≤ k` (`3 ≤ k`) that
contains no `(k + 1)`-clique is `k`-colorable. -/
theorem colorable_of_forall_degree_le_of_cliqueFree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hdeg : ∀ v, G.degree v ≤ k)
    (hclique : G.CliqueFree (k + 1)) : G.Colorable k :=
  brooks_strong_ind hk (Fintype.card V) G rfl hdeg hclique

/-- **Brooks' Theorem** (in terms of `maxDegree`): Every finite simple graph with
`G.maxDegree ≤ k` (`3 ≤ k`) that contains no `(k + 1)`-clique is `k`-colorable. -/
theorem colorable_of_maxDegree_le_of_cliqueFree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hdeg : G.maxDegree ≤ k)
    (hclique : G.CliqueFree (k + 1)) : G.Colorable k :=
  colorable_of_forall_degree_le_of_cliqueFree hk
    (fun v ↦ (G.degree_le_maxDegree v).trans hdeg) hclique

end Brooks

section IndepBound

variable {V : Type*}

/-- Pigeonhole independent-set lower bound from a `k`-coloring: if `G` is `k`-colorable and
`k * (n - 1) < Fintype.card V`, then `G` contains an independent set of size `n`. -/
theorem exists_isNIndepSet_of_colorable [Fintype V] {G : SimpleGraph V} {k n : ℕ}
    (hcol : G.Colorable k) (hn : k * (n - 1) < Fintype.card V) :
    ∃ S : Finset V, G.IsNIndepSet n S := by
  classical
  cases n with
  | zero => exact ⟨∅, ⟨by simp, Finset.card_empty⟩⟩
  | succ m =>
    obtain ⟨C⟩ := hcol
    have hsum : ∑ c : Fin k, #(Finset.univ.filter fun v : V ↦ C v = c) = Fintype.card V := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v; simp
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    obtain ⟨c, _, hc⟩ := Finset.exists_lt_of_sum_lt (by simpa [hsum] using hn :
      ∑ _c : Fin k, m < ∑ c : Fin k, #(Finset.univ.filter fun v : V ↦ C v = c))
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hc)
    exact ⟨S, ⟨fun a ha b hb _ hadj ↦ C.valid hadj
      ((Finset.mem_filter.mp (hSsub ha)).2.trans (Finset.mem_filter.mp (hSsub hb)).2.symm), hScard⟩⟩

end IndepBound

end SimpleGraph
