import Mathlib

/-!
# Structural balance and clusterability of signed graphs (Wasserman–Faust, Chapter 6)

A *signed graph* is a graph whose lines carry a sign, positive or negative. A cycle (or any
closed walk) is *positive* when it contains an even number of negative lines. A signed graph is

* *balanced* when every cycle is positive (Cartwright and Harary 1956);
* *clusterable* when its nodes can be partitioned into subsets (clusters) so that positive lines
  join nodes in the same cluster and negative lines join nodes in different clusters
  (Davis 1967).

The main results, with Wasserman and Faust's numbering, are

* `isBalanced_iff_forall_closedWalk`: balance, defined by cycles, is the same as every closed walk
  being positive. This is the graph-theoretic heart of the matter; with every line negative it is
  König's theorem that a graph without odd cycles is bipartite.
* `isBalanced_iff_exists_bipartition`, **the structure theorem** (Cartwright–Harary): a signed
  graph is balanced if and only if its nodes can be split into two subsets such that every
  positive line joins nodes of the same subset and every negative line joins nodes of different
  subsets.
* `SignedDigraph.IsBalanced`, **Definition 6.2**: a signed digraph is balanced when all its
  semicycles are positive, with `SignedDigraph.isBalanced_iff_exists_bipartition` the structure
  theorem for signed digraphs.
* `IsClusterableFin`, **Definition 6.3**: clusterability, a partition into finitely many clusters.
* `theorem_6_1` and `isClusterable_iff`, **Theorem 6.1** (Davis): a signed graph is clusterable if
  and only if it has no cycle with exactly one negative line.
* `theorem_6_2`, **Theorem 6.2** (Davis): for a complete signed graph, being clusterable, having a
  unique clustering, having no cycle with exactly one negative line, and having no 3-cycle with
  exactly one negative line are equivalent.
* `isBalanced_iff_triangles`, **Flament's theorem** (p. 237): a complete signed graph is balanced
  if and only if all its 3-cycles are positive.
-/

open SimpleGraph

namespace WassermanFaust

/-- A signed graph: a simple graph whose lines are labelled positive or negative. -/
structure SignedGraph (V : Type*) where
  /-- The underlying (undirected) graph. -/
  graph : SimpleGraph V
  /-- `negative e` is `true` when the line `e` is negative. Only lines of `graph` matter. -/
  negative : Sym2 V → Bool

namespace SignedGraph

variable {V : Type*} (S : SignedGraph V)

/-- The number of negative lines on a walk, counted with multiplicity. -/
def negCount {u v : V} (p : S.graph.Walk u v) : ℕ := p.edges.countP S.negative

/-- A closed walk is positive when it has an even number of negative lines. -/
def IsPositive {u : V} (c : S.graph.Walk u u) : Prop := Even (S.negCount c)

/-- **Balance** (Cartwright and Harary): every cycle of the signed graph is positive. -/
def IsBalanced : Prop := ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → S.IsPositive c

/-- **Clusterability** (Davis): there is a partition of the nodes into clusters (the classes of
a setoid) such that each positive line joins two nodes of the same cluster and each negative line
joins nodes of different clusters. -/
def IsClusterable : Prop :=
  ∃ r : Setoid V, ∀ u v, S.graph.Adj u v → (S.negative s(u, v) = true ↔ ¬ r u v)

/-! ### Counting negative lines -/

variable {S}

/-- The sign of a single line as an element of `ZMod 2` (`1` for negative). -/
def sgn (e : Sym2 V) : ZMod 2 := if S.negative e then 1 else 0

lemma negCount_nil {u : V} : S.negCount (Walk.nil : S.graph.Walk u u) = 0 := rfl

lemma negCount_cons {u v w : V} (h : S.graph.Adj u v) (p : S.graph.Walk v w) :
    S.negCount (Walk.cons h p) = S.negCount p + if S.negative s(u, v) then 1 else 0 := by
  simp [negCount, List.countP_cons]

lemma cast_negCount_cons {u v w : V} (h : S.graph.Adj u v) (p : S.graph.Walk v w) :
    (S.negCount (Walk.cons h p) : ZMod 2) = S.sgn s(u, v) + S.negCount p := by
  rw [negCount_cons, sgn]; split_ifs <;> push_cast <;> ring

lemma negCount_append {u v w : V} (p : S.graph.Walk u v) (q : S.graph.Walk v w) :
    S.negCount (p.append q) = S.negCount p + S.negCount q := by
  simp [negCount, Walk.edges_append]

lemma negCount_reverse {u v : V} (p : S.graph.Walk u v) :
    S.negCount p.reverse = S.negCount p := by
  simp [negCount, Walk.edges_reverse]

lemma negCount_copy {u v u' v' : V} (p : S.graph.Walk u v) (hu : u = u') (hv : v = v') :
    S.negCount (p.copy hu hv) = S.negCount p := by
  simp [negCount, Walk.edges_copy]

lemma sgn_add_self (e : Sym2 V) : S.sgn e + S.sgn e = 0 := by
  unfold sgn; split_ifs <;> decide

/-! ### From cycles to closed walks -/

/-- A path that starts and ends at the same node is trivial. -/
lemma Walk.IsPath.length_eq_zero {G : SimpleGraph V} {u : V} {p : G.Walk u u} (hp : p.IsPath) :
    p.length = 0 := by
  cases p with
  | nil => rfl
  | cons h q =>
    exfalso
    have := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at this
    exact this.1 q.end_mem_support

/-- If every cycle is positive, removing the closed detours of a walk (`Walk.bypass`) does not
change the parity of its number of negative lines. -/
lemma cast_negCount_bypass (hS : S.IsBalanced) [DecidableEq V] {u v : V}
    (p : S.graph.Walk u v) : (S.negCount p.bypass : ZMod 2) = S.negCount p := by
  induction p with
  | nil => rfl
  | @cons u w v ha p ih =>
    simp only [Walk.bypass]
    split_ifs with hs
    · -- `u` reappears on the bypassed tail `p'`: split `p'` at `u`.
      set p' := p.bypass with hp'
      have hpath : p'.IsPath := Walk.bypass_isPath p
      have hsplit := Walk.take_spec p' hs
      have htake := hpath.takeUntil hs
      rw [cast_negCount_cons, ← ih, ← hsplit, negCount_append]
      push_cast
      -- the closed walk `u → w ⇝ u` is a cycle or a back-and-forth step, so it is positive
      suffices hc : S.sgn s(u, w) + (S.negCount (p'.takeUntil u hs) : ZMod 2) = 0 by
        rw [← add_assoc, hc, zero_add]
      generalize p'.takeUntil u hs = t at htake ⊢
      rcases t with _ | ⟨h', _ | ⟨h'', q⟩⟩
      · exact (ha.ne rfl).elim
      · rw [negCount_cons, negCount_nil, Sym2.eq_swap, sgn]
        split_ifs <;> decide
      · have hcyc : (Walk.cons ha (Walk.cons h' (Walk.cons h'' q))).IsCycle := by
          rw [Walk.isCycle_iff_isPath_tail_and_le_length]
          refine ⟨?_, by simp⟩
          simpa [Walk.tail_cons] using htake
        have := hS _ _ hcyc
        rw [IsPositive, ← ZMod.natCast_eq_zero_iff_even, cast_negCount_cons] at this
        exact this
    · rw [cast_negCount_cons, cast_negCount_cons, ih]

/-- **Balance via closed walks.** A signed graph is balanced (every cycle positive) if and only if
every closed walk is positive. -/
theorem isBalanced_iff_forall_closedWalk :
    S.IsBalanced ↔ ∀ (u : V) (c : S.graph.Walk u u), S.IsPositive c := by
  refine ⟨fun hS u c => ?_, fun h u c _ => h u c⟩
  classical
  have hb := cast_negCount_bypass hS c
  have h0 : c.bypass.length = 0 := Walk.IsPath.length_eq_zero (Walk.bypass_isPath c)
  have : c.bypass.Nil := Walk.length_eq_zero_iff.mp h0
  rw [this.eq_nil, negCount_nil, Nat.cast_zero, eq_comm, ZMod.natCast_eq_zero_iff_even] at hb
  exact hb

/-! ### The structure theorem -/

/-- Along any walk, the parity of the number of negative lines is the change of side, when
positive lines stay inside `A` or its complement and negative lines cross. -/
lemma cast_negCount_of_bipartition {A : Set V} [DecidablePred (· ∈ A)]
    (hA : ∀ u v, S.graph.Adj u v → (S.negative s(u, v) = true ↔ (u ∈ A ↔ v ∉ A)))
    {u v : V} (p : S.graph.Walk u v) :
    (S.negCount p : ZMod 2) = (if u ∈ A then 1 else 0) + (if v ∈ A then 1 else 0) := by
  induction p with
  | nil => rw [negCount_nil, Nat.cast_zero]; split_ifs <;> decide
  | @cons u w v ha p ih =>
    rw [cast_negCount_cons, ih, sgn]
    have := hA u w ha
    by_cases hu : u ∈ A <;> by_cases hw : w ∈ A <;> by_cases hv : v ∈ A <;>
      by_cases hn : S.negative s(u, w) = true <;> simp_all <;> decide

/-- **The structure theorem** (Cartwright and Harary 1956; Wasserman–Faust, Chapter 6). A signed graph
is balanced if and only if its nodes can be partitioned into two subsets, `A` and its complement
(either may be empty), such that every positive line joins two nodes of the same subset and every
negative line joins nodes of different subsets. -/
theorem isBalanced_iff_exists_bipartition :
    S.IsBalanced ↔ ∃ A : Set V,
      ∀ u v, S.graph.Adj u v → (S.negative s(u, v) = true ↔ (u ∈ A ↔ v ∉ A)) := by
  classical
  constructor
  · intro hS
    rw [isBalanced_iff_forall_closedWalk] at hS
    -- In each connected component, measure the parity of a fixed walk from a chosen root.
    let root : V → V := fun v => (S.graph.connectedComponentMk v).out
    have hreach : ∀ v, S.graph.Reachable (root v) v := fun v =>
      ConnectedComponent.exact (Quot.out_eq (S.graph.connectedComponentMk v))
    let W : ∀ v, S.graph.Walk (root v) v := fun v => (hreach v).some
    refine ⟨{v | (S.negCount (W v) : ZMod 2) = 1}, fun u v huv => ?_⟩
    have hr : root u = root v := by
      simp only [root, ConnectedComponent.connectedComponentMk_eq_of_adj huv]
    have hc := hS _ ((W u).append ((Walk.cons huv (W v).reverse).copy rfl hr.symm))
    rw [IsPositive, ← ZMod.natCast_eq_zero_iff_even, negCount_append, negCount_copy] at hc
    push_cast at hc
    rw [cast_negCount_cons, negCount_reverse, sgn] at hc
    simp only [Set.mem_ofPred_eq]
    generalize (S.negCount (W u) : ZMod 2) = a at hc
    generalize (S.negCount (W v) : ZMod 2) = b at hc
    revert hc
    cases S.negative s(u, v) <;> revert a b <;> decide
  · rintro ⟨A, hA⟩ u c _
    rw [IsPositive, ← ZMod.natCast_eq_zero_iff_even, cast_negCount_of_bipartition hA]
    split_ifs <;> decide

/-! ### Davis's clusterability theorem -/

/-- In a clusterable signed graph, a walk with no negative line stays inside one cluster, and a
walk with exactly one negative line ends in a different cluster from where it started. -/
lemma cluster_of_negCount {r : Setoid V}
    (hr : ∀ u v, S.graph.Adj u v → (S.negative s(u, v) = true ↔ ¬ r u v))
    {u v : V} (p : S.graph.Walk u v) :
    (S.negCount p = 0 → r u v) ∧ (S.negCount p = 1 → ¬ r u v) := by
  induction p with
  | nil => exact ⟨fun _ => r.refl _, fun h => absurd h (by simp [negCount_nil])⟩
  | @cons u w v ha p ih =>
    rw [negCount_cons]
    have := hr u w ha
    cases hn : S.negative s(u, w)
    · have huw : r u w := by simpa [hn] using this
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ⟨fun h => r.trans huw (ih.1 h), fun h h' => ih.2 h (r.trans (r.symm huw) h')⟩
    · have huw : ¬ r u w := by simpa [hn] using this
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_imp_iff,
        Nat.add_eq_right, true_and]
      exact fun h h' => huw (r.trans h' (r.symm (ih.1 h)))

/-- **Davis's clusterability theorem** (Davis 1967; Wasserman–Faust Theorem 6.1). A signed graph is
clusterable if and only if it has no cycle containing exactly one negative line. -/
theorem isClusterable_iff :
    S.IsClusterable ↔ ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → S.negCount c ≠ 1 := by
  classical
  constructor
  · rintro ⟨r, hr⟩ u c _ h
    exact (cluster_of_negCount hr c).2 h (r.refl u)
  · intro h
    -- the clusters are the connected components of the positive lines
    let P : SimpleGraph V := S.graph.deleteEdges {e | S.negative e = true}
    refine ⟨P.reachableSetoid, fun u v huv => ⟨fun hneg hreach => ?_, fun hnot => ?_⟩⟩
    · obtain ⟨p, hp⟩ := (P.reachable_comm.mp hreach).exists_isPath
      let q : S.graph.Walk v u := p.map (Hom.ofLE (S.graph.deleteEdges_le _))
      have hq : q.IsPath := (Walk.isPath_map_iff_of_injective Function.injective_id).mpr hp
      have hpos : ∀ e ∈ q.edges, S.negative e = false := by
        intro e he
        simp only [q, Walk.edges_map, List.mem_map] at he
        obtain ⟨e', he', rfl⟩ := he
        have := p.edges_subset_edgeSet he'
        simp only [P, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_ofPred_eq] at this
        simpa [Hom.ofLE] using this.2
      have hcyc : (Walk.cons huv q).IsCycle :=
        (Walk.cons_isCycle_iff q huv).mpr ⟨hq, fun he => by simp [hpos _ he] at hneg⟩
      have hq0 : S.negCount q = 0 := List.countP_eq_zero.mpr fun e he => by simp [hpos e he]
      exact h u _ hcyc (by rw [negCount_cons, hq0, hneg]; rfl)
    · by_contra hn
      exact hnot (Adj.reachable ((deleteEdges_adj ..).mpr ⟨huv, by simpa using hn⟩))

/-- A balanced signed graph is clusterable (with at most two clusters). -/
theorem IsBalanced.isClusterable (hS : S.IsBalanced) : S.IsClusterable := by
  obtain ⟨A, hA⟩ := isBalanced_iff_exists_bipartition.mp hS
  refine ⟨⟨fun u v => (u ∈ A ↔ v ∈ A), ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩⟩,
    fun u v huv => ?_⟩
  rw [hA u v huv]
  show (u ∈ A ↔ v ∉ A) ↔ ¬ (u ∈ A ↔ v ∈ A)
  tauto

/-! ### Definition 6.3: clusterings into finitely many subsets -/

/-- A setoid whose classes are the clusters of a clustering. -/
def IsClustering (r : Setoid V) : Prop :=
  ∀ u v, S.graph.Adj u v → (S.negative s(u, v) = true ↔ ¬ r u v)

/-- **Definition 6.3** in the book's form: the nodes can be partitioned into a finite number of
subsets (labelled by `Fin n`) such that each positive line joins two nodes in the same subset and
each negative line joins two nodes in different subsets. For a finite node set this is
`IsClusterable`. -/
def IsClusterableFin : Prop :=
  ∃ (n : ℕ) (c : V → Fin n), ∀ u v, S.graph.Adj u v → (S.negative s(u, v) = true ↔ c u ≠ c v)

theorem isClusterableFin_iff [Finite V] : S.IsClusterableFin ↔ S.IsClusterable := by
  constructor
  · rintro ⟨n, c, hc⟩
    exact ⟨Setoid.ker c, fun u v huv => by rw [hc u v huv]; rfl⟩
  · rintro ⟨r, hr⟩
    classical
    have : Fintype (Quotient r) := Fintype.ofFinite _
    let e := Fintype.equivFin (Quotient r)
    refine ⟨_, fun v => e ⟦v⟧, fun u v huv => ?_⟩
    rw [hr u v huv, Ne, e.injective.eq_iff, Quotient.eq]

/-- **Theorem 6.1** (Davis 1967), in the book's form with finitely many clusters: a signed graph
on a finite node set has a clustering if and only if it contains no cycle with exactly one
negative line. -/
theorem theorem_6_1 [Finite V] :
    S.IsClusterableFin ↔ ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → S.negCount c ≠ 1 := by
  rw [isClusterableFin_iff, isClusterable_iff]

/-! ### Theorem 6.2: complete signed graphs -/

/-- In a complete signed graph, `u → v → w → u` is a cycle of length 3. -/
lemma triangle {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hS : S.graph = ⊤) :
    ∃ c : S.graph.Walk u u, c.IsCycle ∧ c.length = 3 ∧
      (S.negCount c : ZMod 2) = S.sgn s(u, v) + S.sgn s(v, w) + S.sgn s(w, u) ∧
      S.negCount c = (if S.negative s(u, v) then 1 else 0) +
        (if S.negative s(v, w) then 1 else 0) + (if S.negative s(w, u) then 1 else 0) := by
  have a1 : S.graph.Adj u v := by rw [hS]; exact huv
  have a2 : S.graph.Adj v w := by rw [hS]; exact hvw
  have a3 : S.graph.Adj w u := by rw [hS]; exact huw.symm
  refine ⟨Walk.cons a1 (Walk.cons a2 (Walk.cons a3 Walk.nil)), ?_, rfl, ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def]; simp [hvw, huw.symm, huv.symm]
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h) <;> simp_all
  · rw [cast_negCount_cons, cast_negCount_cons, cast_negCount_cons, negCount_nil]; push_cast; ring
  · rw [negCount_cons, negCount_cons, negCount_cons, negCount_nil]; ring

/-- In a complete signed graph, a clustering is forced: two distinct nodes are in the same
cluster exactly when the line between them is positive. -/
lemma clustering_complete (hS : S.graph = ⊤) {r : Setoid V} (hr : S.IsClustering r) (u v : V) :
    r u v ↔ (u = v ∨ S.negative s(u, v) = false) := by
  by_cases huv : u = v
  · subst huv; exact ⟨fun _ => Or.inl rfl, fun _ => r.refl u⟩
  · have := hr u v (by rw [hS]; exact huv)
    cases h : S.negative s(u, v) <;> simp_all

/-- **Theorem 6.2** (Davis 1967). For a complete signed graph the following four statements are
equivalent:
1. the graph is clusterable;
2. the graph has a unique clustering;
3. the graph has no cycle (of any length) with exactly one negative line;
4. the graph has no cycle of length 3 with exactly one negative line. -/
theorem theorem_6_2 (hS : S.graph = ⊤) :
    List.TFAE [S.IsClusterable, ∃! r : Setoid V, S.IsClustering r,
      ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → S.negCount c ≠ 1,
      ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → c.length = 3 → S.negCount c ≠ 1] := by
  tfae_have 1 ↔ 3 := isClusterable_iff
  tfae_have 3 → 4 := fun h u c hc _ => h u c hc
  tfae_have 2 → 1 := fun ⟨r, hr, _⟩ => ⟨r, hr⟩
  tfae_have 1 → 2 := by
    rintro ⟨r, hr⟩
    refine ⟨r, hr, fun r' hr' => ?_⟩
    ext u v
    rw [clustering_complete hS hr', clustering_complete hS hr]
  tfae_have 4 → 1 := by
    intro h4
    -- the only candidate: same cluster iff equal or joined by a positive line
    have htrans : ∀ u v w, (u = v ∨ S.negative s(u, v) = false) →
        (v = w ∨ S.negative s(v, w) = false) → (u = w ∨ S.negative s(u, w) = false) := by
      intro u v w h1 h2
      rcases h1 with rfl | h1
      · exact h2
      rcases h2 with rfl | h2
      · exact Or.inr h1
      by_cases huw : u = w
      · exact Or.inl huw
      right
      by_contra hn
      have hn' : S.negative s(u, w) = true := by simpa using hn
      have huv : u ≠ v := by rintro rfl; simp_all
      have hvw : v ≠ w := by rintro rfl; simp_all
      obtain ⟨c, hc, hl, -, hcount⟩ := triangle huv hvw huw hS
      apply h4 u c hc hl
      rw [hcount, Sym2.eq_swap (a := w), h1, h2, hn']
      rfl
    refine ⟨⟨fun u v => u = v ∨ S.negative s(u, v) = false,
      ⟨fun _ => Or.inl rfl, fun {u v} h => ?_, fun {u v w} => htrans u v w⟩⟩, fun u v huv => ?_⟩
    · rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (by rwa [Sym2.eq_swap])
    · have : u ≠ v := huv.ne
      cases h : S.negative s(u, v) <;> simp_all
  tfae_finish

lemma iff_of_sgn_eq {n : Bool} {a b : Prop} [Decidable a] [Decidable b]
    (h : (if n then 1 else 0 : ZMod 2) = (if a then 1 else 0) + (if b then 1 else 0)) :
    (n = true ↔ (a ↔ ¬ b)) := by
  by_cases ha : a <;> by_cases hb : b <;> cases n <;> simp_all

/-- **Flament's theorem** (1963; Wasserman–Faust p. 237). A complete signed graph is balanced if
and only if every cycle of length 3 is positive. -/
theorem isBalanced_iff_triangles (hS : S.graph = ⊤) :
    S.IsBalanced ↔ ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → c.length = 3 →
      S.IsPositive c := by
  classical
  refine ⟨fun h u c hc _ => h u c hc, fun h => ?_⟩
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · intro u; exact isEmptyElim u
  rw [isBalanced_iff_exists_bipartition]
  have htri : ∀ u v w, u ≠ v → v ≠ w → u ≠ w →
      S.sgn s(u, v) + S.sgn s(v, w) + S.sgn s(w, u) = 0 := by
    intro u v w huv hvw huw
    obtain ⟨c, hc, hl, hcast, -⟩ := triangle huv hvw huw hS
    have := h u c hc hl
    rwa [IsPositive, ← ZMod.natCast_eq_zero_iff_even, hcast] at this
  -- `v` goes on the other side from `o` exactly when the line `o v` is negative
  let A : Set V := {v | v ≠ o ∧ S.sgn s(o, v) = 1}
  have hχ : ∀ v, ((if v ∈ A then 1 else 0 : ZMod 2)) = if v = o then 0 else S.sgn s(o, v) := by
    intro v
    by_cases hv : v = o
    · simp [A, hv]
    · simp only [A, Set.mem_ofPred_eq, hv, ↓reduceIte]
      unfold sgn; split_ifs <;> simp_all
  refine ⟨A, fun u v huv => iff_of_sgn_eq ?_⟩
  have hne : u ≠ v := huv.ne
  change S.sgn s(u, v) = _
  rw [hχ, hχ]
  by_cases hu : u = o
  · subst hu; simp [hne.symm]
  by_cases hv : v = o
  · subst hv; simp [hu, Sym2.eq_swap]
  simp only [hu, hv, ↓reduceIte]
  have := htri o u v (Ne.symm hu) hne (Ne.symm hv)
  rw [Sym2.eq_swap (a := v)] at this
  generalize S.sgn s(o, u) = a at this ⊢
  generalize S.sgn s(u, v) = b at this ⊢
  generalize S.sgn s(o, v) = c at this ⊢
  revert a b c; decide

end SignedGraph

/-! ### Definition 6.2: signed digraphs -/

/-- A signed digraph: a directed graph whose arcs are labelled positive or negative. -/
structure SignedDigraph (V : Type*) where
  /-- `arc u v` holds when there is an arc from `u` to `v` (loops are ignored). -/
  arc : V → V → Prop
  /-- `negative u v` is `true` when the arc from `u` to `v` is negative. -/
  negative : V → V → Bool

namespace SignedDigraph

variable {V : Type*} (D : SignedDigraph V)

open Classical in
/-- The signed graph of semipaths: two distinct nodes are joined when an arc goes between them in
either direction, and the line is negative when such an arc is negative. When reciprocated arcs
carry the same sign (`SignsAgree`), each line has the sign of the arcs it comes from. -/
noncomputable def toSignedGraph : SignedGraph V where
  graph :=
    { Adj := fun u v => u ≠ v ∧ (D.arc u v ∨ D.arc v u)
      symm := ⟨fun _ _ ⟨h, h'⟩ => ⟨h.symm, h'.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  negative := Sym2.lift ⟨fun u v => (decide (D.arc u v) && D.negative u v) ||
    (decide (D.arc v u) && D.negative v u), fun _ _ => Bool.or_comm _ _⟩

/-- Reciprocated arcs `u → v` and `v → u` carry the same sign. -/
def SignsAgree : Prop := ∀ u v, D.arc u v → D.arc v u → D.negative u v = D.negative v u

/-- **Definition 6.2** (Wasserman–Faust). A signed digraph is balanced if and only if all its
semicycles have positive signs. A semicycle ignores the directions of the arcs: it is a cycle of
`toSignedGraph`, and its sign is the product of the signs of its arcs. -/
def IsBalanced : Prop := D.toSignedGraph.IsBalanced

variable {D}

lemma negative_toSignedGraph (hD : D.SignsAgree) {u v : V} (h : D.arc u v) :
    D.toSignedGraph.negative s(u, v) = D.negative u v := by
  classical
  simp only [toSignedGraph, Sym2.lift_mk, h, decide_true, Bool.true_and]
  by_cases h' : D.arc v u
  · rw [hD u v h h']; simp [h']
  · simp [h']

/-- **The structure theorem for signed digraphs** (Cartwright and Harary). If reciprocated arcs
carry the same sign, a signed digraph is balanced if and only if its nodes split into two subsets
with every positive arc inside a subset and every negative arc between the subsets. -/
theorem isBalanced_iff_exists_bipartition (hD : D.SignsAgree) :
    D.IsBalanced ↔ ∃ A : Set V,
      ∀ u v, u ≠ v → D.arc u v → (D.negative u v = true ↔ (u ∈ A ↔ v ∉ A)) := by
  rw [IsBalanced, SignedGraph.isBalanced_iff_exists_bipartition]
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A, fun u v huv h => ?_⟩
    rw [← negative_toSignedGraph hD h]
    exact hA u v ⟨huv, Or.inl h⟩
  · rintro ⟨A, hA⟩
    refine ⟨A, fun u v ⟨huv, h⟩ => ?_⟩
    rcases h with h | h
    · rw [negative_toSignedGraph hD h]; exact hA u v huv h
    · rw [Sym2.eq_swap, negative_toSignedGraph hD h, hA v u huv.symm h]
      tauto

end SignedDigraph

end WassermanFaust
