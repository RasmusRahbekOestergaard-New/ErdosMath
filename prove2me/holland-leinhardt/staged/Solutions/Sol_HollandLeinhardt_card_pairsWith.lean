import Mathlib
import Definitions.Def_HL_Counting
import Theorems.Thm_HollandLeinhardt_card_filter_inter_eq

open Finset
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution (k j : ℕ) :
    #(pairsWith V k j) = (Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) *
      k.choose j := by
  rw [card_filter, sum_product]
  have : ∀ K ∈ subsets V k, (∑ L ∈ subsets V k, if #(K ∩ L) = j then 1 else 0)
      = (Fintype.card V - k).choose (k - j) * k.choose j := by
    intro K hK
    rw [← card_filter, card_filter_inter_eq K (mem_powersetCard.mp hK).2, mul_comm]
  rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, smul_eq_mul, mul_assoc]
