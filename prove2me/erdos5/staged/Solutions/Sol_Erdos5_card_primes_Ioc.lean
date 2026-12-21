import Mathlib
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs

open Finset Filter Real
open scoped Topology
open Erdos5
theorem solution (y w : ℕ) (hyw : y ≤ w) :
    ((Ioc y w).filter Nat.Prime).card = Nat.primeCounting w - Nat.primeCounting y := by
  have hw : Nat.primeCounting w = ((range (w + 1)).filter Nat.Prime).card :=
    Nat.count_eq_card_filter_range _ _
  have hy : Nat.primeCounting y = ((range (y + 1)).filter Nat.Prime).card :=
    Nat.count_eq_card_filter_range _ _
  have hunion : (range (w + 1)).filter Nat.Prime =
      (range (y + 1)).filter Nat.Prime ∪ (Ioc y w).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range, mem_union, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : p < y + 1
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h3⟩, h2⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h2⟩
  have hdisj : Disjoint ((range (y + 1)).filter Nat.Prime) ((Ioc y w).filter Nat.Prime) := by
    rw [disjoint_left]
    intro p hp hp'
    simp only [mem_filter, mem_range, mem_Ioc] at hp hp'
    omega
  rw [hw, hy, hunion, card_union_of_disjoint hdisj]
  omega
