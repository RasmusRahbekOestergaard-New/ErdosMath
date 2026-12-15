import Mathlib
import Definitions.Def_E128_Basic

open Erdos128
open SimpleGraph
theorem solution {V : Type*} [Fintype V] {G : SimpleGraph V} {s : Set V}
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
