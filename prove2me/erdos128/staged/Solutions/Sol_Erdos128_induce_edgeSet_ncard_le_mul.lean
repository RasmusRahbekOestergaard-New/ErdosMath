import Mathlib
import Definitions.Def_E128_Blowup

open Erdos128
open SimpleGraph Finset
theorem solution {V : Type*} {G : SimpleGraph V} {S T Y : Set V}
    (hT : T.Finite) (hY : Y.Finite)
    (h : ∀ p ∈ S, ∀ q ∈ S, G.Adj p q → p ∈ T ∧ q ∈ Y ∨ p ∈ Y ∧ q ∈ T) :
    (G.induce S).edgeSet.ncard ≤ T.ncard * Y.ncard := by
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    ← Set.ncard_prod]
  calc ((Sym2.map Subtype.val) '' (G.induce S).edgeSet).ncard
      ≤ ((fun pq : V × V => s(pq.1, pq.2)) '' (T ×ˢ Y)).ncard := by
        apply Set.ncard_le_ncard _ ((hT.prod hY).image _)
        rintro _ ⟨e, he, rfl⟩
        induction e using Sym2.ind with
        | _ p q =>
          rw [mem_edgeSet, comap_adj, Function.Embedding.subtype_apply] at he
          rcases h p p.2 q q.2 he with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · exact ⟨(p.1, q.1), ⟨hp, hq⟩, rfl⟩
          · exact ⟨(q.1, p.1), ⟨hq, hp⟩, Sym2.eq_swap⟩
    _ ≤ (T ×ˢ Y).ncard := Set.ncard_image_le (hT.prod hY)
