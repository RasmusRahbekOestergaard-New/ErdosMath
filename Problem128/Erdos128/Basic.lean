import Mathlib

/-!
# Erdős Problem 128: statement and basic reductions

The statement is copied from `erdos_128` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/128.lean`).

A graph `G` on `V` is *dense on halves* if every vertex set `V'` with `2|V'| + 1 ≥ n`
(that is, `|V'| ≥ ⌊n/2⌋`) induces more than `n²/50` edges. The conjecture says such a graph
contains a triangle.
-/

namespace Erdos128

open SimpleGraph

/-- Every vertex set of size at least `⌊n/2⌋` induces more than `n²/50` edges. -/
def DenseOnHalves {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
    50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2

/-- Erdős Problem 128, exactly as stated in formal-conjectures. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3

theorem statement_iff :
    Statement ↔ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      DenseOnHalves G → ¬ G.CliqueFree 3 := Iff.rfl

/-- Induced edge counts are monotone in the graph. -/
theorem induce_edgeSet_ncard_mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H)
    (s : Set V) : (G.induce s).edgeSet.ncard ≤ (H.induce s).edgeSet.ncard := by
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  exact edgeSet_mono (comap_monotone _ hGH)

/-- Being dense on halves is preserved by adding edges. -/
theorem DenseOnHalves.mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H)
    (hG : DenseOnHalves G) : DenseOnHalves H := fun s hs =>
  lt_of_lt_of_le (hG s hs) (Nat.mul_le_mul_left _ (induce_edgeSet_ncard_mono hGH s))

/-- On a finite vertex type, every triangle-free graph lies below a maximal triangle-free
graph (one where adding any edge creates a triangle). -/
theorem exists_maximal_cliqueFree {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) :
    ∃ H, G ≤ H ∧ H.CliqueFree 3 ∧ ∀ H', H ≤ H' → H'.CliqueFree 3 → H' = H := by
  obtain ⟨H, hGH, hH⟩ :=
    (Set.toFinite {H : SimpleGraph V | H.CliqueFree 3}).exists_le_maximal (a := G) hG
  exact ⟨H, hGH, hH.prop, fun H' hHH' hH' => (hH.eq_of_le hH' hHH').symm⟩

/-- **Reduction to maximal triangle-free graphs.** Erdős Problem 128 holds as soon as it holds
for maximal triangle-free graphs: a triangle-free counterexample can always be completed to a
maximal triangle-free counterexample on the same vertex set. -/
theorem statement_of_maximal
    (h : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
      (∀ H', G ≤ H' → H'.CliqueFree 3 → H' = G) → ¬ DenseOnHalves G) :
    Statement := by
  intro V _ G hdense hfree
  obtain ⟨H, hGH, hH, hmax⟩ := exists_maximal_cliqueFree G hfree
  exact h V H hH hmax (DenseOnHalves.mono hGH hdense)

/-- An independent set of at least `⌊n/2⌋` vertices is a half with no edges, so the graph is not
dense on halves. -/
theorem not_denseOnHalves_of_isIndepSet {V : Type*} [Fintype V] {G : SimpleGraph V} {s : Set V}
    (hs : G.IsIndepSet s) (hcard : 2 * s.ncard + 1 ≥ Fintype.card V) : ¬ DenseOnHalves G := by
  intro hG
  have h0 : (G.induce s).edgeSet = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro h
      rw [mem_edgeSet] at h
      exact hs a.2 b.2 (fun hab => h.ne (Subtype.ext hab)) h
  have := hG s hcard
  simp [h0] at this

/-- In a triangle-free graph that is dense on halves, every vertex has degree below `⌊n/2⌋`:
its neighbourhood is an independent set. -/
theorem degree_lt_of_denseOnHalves {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hfree : G.CliqueFree 3) (hG : DenseOnHalves G) (v : V) :
    2 * G.degree v + 1 < Fintype.card V := by
  by_contra h
  replace h := not_lt.mp h
  apply not_denseOnHalves_of_isIndepSet _ (s := G.neighborSet v) _ hG
  · intro a ha b hb hab hadj
    exact hfree {v, a, b} (by
      rw [is3Clique_triple_iff]
      exact ⟨ha, hb, hadj⟩)
  · have : (G.neighborSet v).ncard = G.degree v := by
      rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    omega

end Erdos128
