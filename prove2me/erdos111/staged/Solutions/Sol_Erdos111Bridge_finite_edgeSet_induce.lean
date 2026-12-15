import Mathlib
import Definitions.Def_E111_Bridge

universe u 

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Plasma FC
variable {V : Type*} {G : SimpleGraph V}
theorem solution (S : Set V) (hS : S.Finite) :
    ((⊤ : G.Subgraph).induce S).edgeSet.Finite := by
  have : Finite S := hS.to_subtype
  refine (Set.finite_range (Sym2.map (Subtype.val : S → V))).subset ?_
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : ((⊤ : G.Subgraph).induce S).Adj x y := he
    exact ⟨s(⟨x, hxy.1⟩, ⟨y, hxy.2.1⟩), rfl⟩
