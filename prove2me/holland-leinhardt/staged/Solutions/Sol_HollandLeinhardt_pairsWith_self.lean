import Mathlib
import Definitions.Def_HL_Counting

open Finset
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution (k : ℕ) :
    pairsWith V k k = (subsets V k).map ⟨fun K => (K, K), fun _ _ h => (Prod.mk.inj h).1⟩ := by
  ext ⟨K, L⟩
  simp only [mem_filter, mem_product, mem_powersetCard, subset_univ, true_and, mem_map]
  constructor
  · rintro ⟨⟨hK, hL⟩, h⟩
    have h1 : K ∩ L = K := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : K ∩ L = L := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact ⟨K, hK, by rw [← h2, h1]; rfl⟩
  · rintro ⟨K', hK', h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨⟨hK', hK'⟩, by rw [inter_self, hK']⟩
