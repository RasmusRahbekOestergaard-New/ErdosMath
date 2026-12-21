import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs
import Definitions.Def_E5_TwinSieve

open Finset Filter Real
open scoped Topology
open Erdos5
open Classical
theorem solution (x g : ℕ) (hg : Odd g) :
    #{n ∈ range x | n.Prime ∧ (n + g).Prime} ≤ 1 := by
  have hsub : {n ∈ range x | n.Prime ∧ (n + g).Prime} ⊆ {2} := by
    intro n hn
    rw [mem_filter] at hn
    rw [mem_singleton]
    obtain ⟨-, hn1, hn2⟩ := hn
    rcases hn1.eq_two_or_odd' with h | h
    · exact h
    · have heven : Even (n + g) := h.add_odd hg
      have := (Nat.Prime.even_iff hn2).1 heven
      have := hn1.two_le
      obtain ⟨k, hk⟩ := hg
      omega
  simpa using card_le_card hsub
