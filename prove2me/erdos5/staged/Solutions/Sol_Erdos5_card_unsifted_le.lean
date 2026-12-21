import Mathlib
import Definitions.Def_E5_Covering

open Finset
open Erdos5
theorem solution (C z y : ℕ) :
    (unsifted (C * y) z y).card ≤
      2 ^ (z + 1).primesBelow.card * (C * y).sqrt + C * Nat.primeCounting (C * y) := by
  classical
  have hsub : unsifted (C * y) z y ⊆ Nat.smoothNumbersUpTo (C * y) (z + 1) ∪
      ((range C ×ˢ (C * y + 1).primesBelow).image fun kq => kq.1 * kq.2) := by
    intro m hm
    simp only [unsifted, mem_filter, mem_Icc] at hm
    obtain ⟨⟨hm1, hmU⟩, hm⟩ := hm
    rw [mem_union]
    by_cases hsm : m ∈ Nat.smoothNumbers (z + 1)
    · exact Or.inl (by
        rw [Nat.smoothNumbersUpTo, mem_filter, mem_range]; exact ⟨by omega, hsm⟩)
    · right
      rw [Nat.mem_smoothNumbers'] at hsm
      push Not at hsm
      obtain ⟨q, hq, hqm, hzq⟩ := hsm
      have hyq : y < q := by
        by_contra h
        exact hm q hq (by omega) (by omega) hqm
      obtain ⟨k, rfl⟩ := hqm
      have hkC : k < C := by
        by_contra h
        have h1 : C * q ≤ k * q := Nat.mul_le_mul_right q (by omega)
        have h2 : C * y < C * q := Nat.mul_lt_mul_of_pos_left hyq (by
          rcases Nat.eq_zero_or_pos C with rfl | h0
          · rw [zero_mul] at hmU; omega
          · exact h0)
        rw [mul_comm q k] at hmU
        omega
      have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hm1)
      have hqU : q ≤ C * y := le_trans (Nat.le_mul_of_pos_right q hk) hmU
      rw [mem_image]
      refine ⟨(k, q), ?_, mul_comm _ _⟩
      rw [mem_product, mem_range, Nat.primesBelow, mem_filter, mem_range]
      exact ⟨hkC, by omega, hq⟩
  calc (unsifted (C * y) z y).card
      ≤ (Nat.smoothNumbersUpTo (C * y) (z + 1)).card +
        ((range C ×ˢ (C * y + 1).primesBelow).image fun kq => kq.1 * kq.2).card :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ 2 ^ (z + 1).primesBelow.card * (C * y).sqrt + C * Nat.primeCounting (C * y) := by
        refine add_le_add (Nat.smoothNumbersUpTo_card_le _ _) (card_image_le.trans ?_)
        rw [card_product, card_range, Nat.primesBelow_card_eq_primeCounting']
        rfl
