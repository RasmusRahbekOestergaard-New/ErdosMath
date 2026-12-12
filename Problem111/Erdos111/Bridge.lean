import Mathlib

/-!
# Erdős Problem 111: bridging two Lean statements

There are two Lean statements of Erdős Problem 111.

* **formal-conjectures** (google-deepmind/formal-conjectures,
  `FormalConjectures/ErdosProblems/111.lean`, theorem `erdos_111`). Its `hG G n` is a supremum
  over vertex sets `S` with `S.ncard = n` of the bipartite distance of the *induced* graph
  `G.induce S`. Its `chromaticCardinal` lives in `FormalConjecturesForMathlib`.
* **Plasma AI** (plasma-ai/erdos-111, `Challenge.lean`, theorem `Erdos111.erdos_111`). This is
  the statement its Lean proof (`Solution.lean`) is checked against. Its `h G n` is a
  supremum over *all* subgraphs `H : G.Subgraph` with finitely many vertices, `n` of them.

The definitions below are copied verbatim (up to namespaces) from those two files; both
projects are Apache-2.0. We prove here, with no `sorry` and only the standard axioms, that the
Plasma statement implies the formal-conjectures statement (`fc_erdos_111_of_plasma`).

Along the way:

* the two `chromaticCardinal` definitions agree (`Plasma.chromaticCardinal_eq`);
* `h G n ≤ hG G n` for every `n ≥ 1` (`h_le_hG`).

The bound needs `n ≥ 1`. For `n = 0`, the formal-conjectures `hG G 0` also ranges over
*infinite* sets `S` (whose `ncard` is `0`), so it can be positive: take `S` infinite such that
`G.induce S` has a triangle and no other edges. Plasma's `h G 0` is always `0`. This changes
nothing for the limit statement, which ignores finitely many `n`.
-/

open Filter Cardinal SimpleGraph Set
open scoped Cardinal

universe u

/-! ## The formal-conjectures definitions -/

namespace FC

/-- formal-conjectures: the minimum number of edges to delete from `G` to make it bipartite. -/
noncomputable def bipartiteDistance {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
    Set.ncard (G.edgeSet \ H.edgeSet) = k}

/-- formal-conjectures: `h_G(n)`. -/
noncomputable def hG {V : Type*} (G : SimpleGraph V) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Set V, S.ncard = n ∧ bipartiteDistance (G.induce S) = k}

/-- formal-conjectures (`FormalConjecturesForMathlib`): the chromatic cardinal. -/
noncomputable def chromaticCardinal {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

/-- The statement `erdos_111` of formal-conjectures (vertex types in `Type`). -/
def Erdos111Statement : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), chromaticCardinal G = ℵ_ 1 →
    Filter.Tendsto (fun n : ℕ => (hG G n : ℝ) / n) Filter.atTop Filter.atTop

end FC

/-! ## The Plasma AI definitions (`Challenge.lean`) -/

namespace Plasma

/-- Plasma: the least number of edges whose deletion leaves the subgraph `H` bipartite. -/
noncomputable def bipartizationNumber {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : ℕ :=
  sInf {k : ℕ | ∃ D ⊆ H.edgeSet, D.ncard = k ∧ (H.deleteEdges D).coe.IsBipartite}

/-- Plasma: `h G n`. -/
noncomputable def h {V : Type*} (G : SimpleGraph V) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ H : G.Subgraph, H.verts.Finite ∧ H.verts.ncard = n ∧
    bipartizationNumber H = k}

/-- Plasma: the chromatic cardinal. -/
noncomputable def chromaticCardinal {V : Type u} (G : SimpleGraph V) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ α : Type u, Cardinal.mk α = κ ∧ Nonempty (G.Coloring α)}

/-- The statement `Erdos111.erdos_111` of Plasma's `Challenge.lean`, for vertex types in
`Type` (Plasma states it for every universe). -/
def Erdos111Statement : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), chromaticCardinal G = ℵ₁ →
    Tendsto (fun n : ℕ => (h G n : ℝ) / n) atTop atTop

/-- The two chromatic cardinals are the same. -/
theorem chromaticCardinal_eq {V : Type u} (G : SimpleGraph V) :
    chromaticCardinal G = FC.chromaticCardinal G := by
  unfold chromaticCardinal FC.chromaticCardinal
  congr 1
  ext κ
  constructor
  · rintro ⟨α, hα, hc⟩
    exact ⟨α, hα, hc⟩
  · rintro ⟨α, hα, hc⟩
    exact ⟨α, hα, hc⟩

end Plasma

/-! ## Comparing `h` and `hG` -/

namespace Erdos111Bridge

open Plasma FC

variable {V : Type*} {G : SimpleGraph V}

/-- The empty graph is bipartite. -/
theorem bot_isBipartite {W : Type*} : (⊥ : SimpleGraph W).IsBipartite :=
  ⟨Coloring.mk (fun _ => 0) (by simp)⟩

/-- The infimum defining `bipartiteDistance` is attained. -/
theorem exists_bipartiteDistance {W : Type*} (G' : SimpleGraph W) :
    ∃ H : SimpleGraph W, H ≤ G' ∧ H.IsBipartite ∧
      Set.ncard (G'.edgeSet \ H.edgeSet) = bipartiteDistance G' :=
  Nat.sInf_mem (s := {k : ℕ | ∃ H : SimpleGraph W, H ≤ G' ∧ H.IsBipartite ∧
    Set.ncard (G'.edgeSet \ H.edgeSet) = k}) ⟨_, ⊥, bot_le, bot_isBipartite, rfl⟩

/-- Deleting edges inside `H` can only be cheaper than deleting edges inside the induced graph
on its vertex set. -/
theorem bipartizationNumber_le (H : G.Subgraph) (hfin : H.verts.Finite) :
    bipartizationNumber H ≤ bipartiteDistance (G.induce H.verts) := by
  have : Finite H.verts := hfin.to_subtype
  obtain ⟨H', hH'le, hH'bip, hcard⟩ := exists_bipartiteDistance (G.induce H.verts)
  set Δ := (G.induce H.verts).edgeSet \ H'.edgeSet
  let D : Set (Sym2 V) := (Sym2.map Subtype.val '' Δ) ∩ H.edgeSet
  have hΔfin : Δ.Finite := Set.toFinite _
  have hD : D.ncard ≤ Δ.ncard :=
    (Set.ncard_le_ncard Set.inter_subset_left (hΔfin.image _)).trans (Set.ncard_image_le hΔfin)
  have hbip : (H.deleteEdges D).coe.IsBipartite := by
    refine Colorable.mono_left ?_ hH'bip
    intro a b hab
    simp only [Subgraph.coe_adj, Subgraph.deleteEdges_adj] at hab
    obtain ⟨hHab, hnot⟩ := hab
    by_contra hH'ab
    apply hnot
    refine ⟨⟨s(a, b), ?_, rfl⟩, hHab⟩
    refine ⟨?_, hH'ab⟩
    exact (G.induce H.verts).mem_edgeSet.2 (H.adj_sub hHab)
  calc bipartizationNumber H ≤ D.ncard :=
        Nat.sInf_le ⟨D, Set.inter_subset_right, rfl, hbip⟩
    _ ≤ Δ.ncard := hD
    _ = bipartiteDistance (G.induce H.verts) := hcard

/-- For `n ≥ 1` the set defining `hG G n` is bounded above (by `n * n`). -/
theorem bddAbove_hG_set (n : ℕ) (hn : 1 ≤ n) :
    BddAbove {k : ℕ | ∃ S : Set V, S.ncard = n ∧ bipartiteDistance (G.induce S) = k} := by
  refine ⟨n * n, ?_⟩
  rintro k ⟨S, hS, rfl⟩
  have hSfin : S.Finite := Set.finite_of_ncard_pos (by omega)
  have : Finite S := hSfin.to_subtype
  calc bipartiteDistance (G.induce S)
      ≤ ((G.induce S).edgeSet \ (⊥ : SimpleGraph S).edgeSet).ncard :=
        Nat.sInf_le ⟨⊥, bot_le, bot_isBipartite, rfl⟩
    _ ≤ (Set.univ : Set (Sym2 S)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Nat.card (Sym2 S) := Set.ncard_univ _
    _ ≤ Nat.card (S × S) := Nat.card_le_card_of_surjective _ Sym2.mk_surjective
    _ = n * n := by rw [Nat.card_prod, Nat.card_coe_set_eq, hS]

/-- The edges of the induced subgraph `(⊤ : G.Subgraph).induce S` with `S` finite form a finite
set. -/
theorem finite_edgeSet_induce (S : Set V) (hS : S.Finite) :
    ((⊤ : G.Subgraph).induce S).edgeSet.Finite := by
  have : Finite S := hS.to_subtype
  refine (Set.finite_range (Sym2.map (Subtype.val : S → V))).subset ?_
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : ((⊤ : G.Subgraph).induce S).Adj x y := he
    exact ⟨s(⟨x, hxy.1⟩, ⟨y, hxy.2.1⟩), rfl⟩

/-- Conversely, the induced graph on a finite set `S` costs at most what its induced subgraph
costs. -/
theorem bipartiteDistance_le (S : Set V) (hS : S.Finite) :
    bipartiteDistance (G.induce S) ≤ bipartizationNumber ((⊤ : G.Subgraph).induce S) := by
  set H := (⊤ : G.Subgraph).induce S
  have hne : {k : ℕ | ∃ D ⊆ H.edgeSet, D.ncard = k ∧ (H.deleteEdges D).coe.IsBipartite}.Nonempty
  · refine ⟨_, H.edgeSet, subset_rfl, rfl, Colorable.mono_left ?_ bot_isBipartite⟩
    intro a b hab
    simp only [Subgraph.coe_adj, Subgraph.deleteEdges_adj] at hab
    exact hab.2 hab.1
  refine le_csInf hne ?_
  rintro k ⟨D, hDsub, rfl, hbip⟩
  -- the bipartite graph on `S` left after deleting `D`
  let H' : SimpleGraph S := (H.deleteEdges D).coe
  have hH'le : H' ≤ G.induce S := fun a b hab => by
    have h1 : (H.deleteEdges D).Adj a.1 b.1 := hab
    have : G.Adj a.1 b.1 := (H.deleteEdges D).adj_sub h1
    simpa using this
  have hDfin : D.Finite := (finite_edgeSet_induce S hS).subset hDsub
  calc bipartiteDistance (G.induce S)
      ≤ ((G.induce S).edgeSet \ H'.edgeSet).ncard := Nat.sInf_le ⟨H', hH'le, hbip, rfl⟩
    _ ≤ D.ncard := by
      refine Set.ncard_le_ncard_of_injOn (Sym2.map Subtype.val) ?_
        (Sym2.map.injective Subtype.val_injective).injOn hDfin
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨hab, hnot⟩ := he
        have hab' : (G.induce S).Adj a b := hab
        have hH : H.Adj a b := ⟨a.2, b.2, hab'⟩
        by_contra hD
        exact hnot (show H'.Adj a b from ⟨hH, hD⟩)

/-- For `n ≥ 1` the set defining Plasma's `h G n` is bounded above (by `n * n`). -/
theorem bddAbove_h_set (n : ℕ) (hn : 1 ≤ n) :
    BddAbove {k : ℕ | ∃ H : G.Subgraph, H.verts.Finite ∧ H.verts.ncard = n ∧
      bipartizationNumber H = k} := by
  obtain ⟨b, hb⟩ := bddAbove_hG_set (G := G) n hn
  refine ⟨b, ?_⟩
  rintro k ⟨H, hfin, hcard, rfl⟩
  exact (bipartizationNumber_le H hfin).trans (hb ⟨H.verts, hcard, rfl⟩)

/-- formal-conjectures' `hG G n` is at most Plasma's `h G n`, for `n ≥ 1`. -/
theorem hG_le_h (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n) : hG G n ≤ h G n := by
  set A := {k : ℕ | ∃ S : Set V, S.ncard = n ∧ bipartiteDistance (G.induce S) = k}
  by_cases hA : A.Nonempty
  · obtain ⟨S, hS, hk⟩ := Nat.sSup_mem hA (bddAbove_hG_set n hn)
    have hSfin : S.Finite := Set.finite_of_ncard_pos (by omega)
    have : hG G n = bipartiteDistance (G.induce S) := hk.symm
    rw [this]
    refine (bipartiteDistance_le S hSfin).trans ?_
    exact le_csSup (bddAbove_h_set n hn) ⟨_, hSfin, hS, rfl⟩
  · have : hG G n = 0 := by
      rw [Set.not_nonempty_iff_eq_empty] at hA
      show sSup A = 0
      rw [hA]; exact csSup_empty
    rw [this]
    exact Nat.zero_le _

/-- Plasma's `h G n` is at most formal-conjectures' `hG G n`, for `n ≥ 1`. -/
theorem h_le_hG (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n) : h G n ≤ hG G n := by
  set B := {k : ℕ | ∃ H : G.Subgraph, H.verts.Finite ∧ H.verts.ncard = n ∧
    bipartizationNumber H = k}
  by_cases hB : BddAbove B ∧ B.Nonempty
  · obtain ⟨H, hfin, hcard, hk⟩ := Nat.sSup_mem hB.2 hB.1
    have : h G n = bipartizationNumber H := hk.symm
    rw [this]
    refine (bipartizationNumber_le H hfin).trans ?_
    exact le_csSup (bddAbove_hG_set n hn) ⟨H.verts, hcard, rfl⟩
  · have : h G n = 0 := by
      rcases not_and_or.1 hB with hb | hne
      · exact Nat.sSup_of_not_bddAbove hb
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        show sSup B = 0
        rw [hne]; exact csSup_empty
    rw [this]
    exact Nat.zero_le _

/-- **Bridge.** Plasma's `erdos_111` (the statement its Lean proof is checked against) implies
the `erdos_111` of formal-conjectures. -/
theorem fc_erdos_111_of_plasma (hP : Plasma.Erdos111Statement) : FC.Erdos111Statement := by
  intro V G hG1
  have hP' := hP V G (by rw [Plasma.chromaticCardinal_eq]; exact hG1)
  refine tendsto_atTop_mono' atTop ?_ hP'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact div_le_div_of_nonneg_right (by exact_mod_cast h_le_hG G n hn) (Nat.cast_nonneg n)

end Erdos111Bridge

namespace Erdos111Bridge

open Plasma FC

/-- **The two `h`-functions agree for every `n ≥ 1`.** -/
theorem h_eq_hG {V : Type*} (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n) : h G n = hG G n :=
  le_antisymm (h_le_hG G n hn) (hG_le_h G n hn)

/-- The converse bridge: the formal-conjectures statement implies Plasma's (for `Type`). So the
two Lean statements of Erdős Problem 111 are equivalent. -/
theorem plasma_erdos_111_of_fc (hF : FC.Erdos111Statement) : Plasma.Erdos111Statement := by
  intro V G hG1
  have hF' := hF V G (by rw [← Plasma.chromaticCardinal_eq]; exact hG1)
  refine hF'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [h_eq_hG G n hn]

end Erdos111Bridge
