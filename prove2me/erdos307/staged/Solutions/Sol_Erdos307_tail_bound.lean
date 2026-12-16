import Mathlib
import Definitions.Def_E307_Basic
import Theorems.Thm_Erdos307_structure_thm

open Erdos307
open Finset
theorem solution {P Q : Finset ℕ}
    (hP : (P : Set ℕ).Pairwise Nat.Coprime) (hQ : (Q : Set ℕ).Pairwise Nat.Coprime)
    (hP0 : ∀ p ∈ P, 0 < p) (hQ0 : ∀ q ∈ Q, 0 < q)
    (h : (∑ p ∈ P, (1 : ℚ) / p) * (∑ q ∈ Q, (1 : ℚ) / q) = 1) {r : ℕ} (hr : r ∈ Q) :
    r * ∏ t ∈ Q.erase r, t = num P ∧ r ≤ num P := by
  obtain ⟨ha, -, -⟩ := structure_thm hP hQ hP0 hQ0 h
  have hprod : r * ∏ t ∈ Q.erase r, t = ∏ t ∈ Q, t := mul_prod_erase Q (fun t => t) hr
  refine ⟨by rw [hprod, ha], ?_⟩
  rw [ha, ← hprod]
  exact Nat.le_mul_of_pos_right r (prod_pos fun t ht => hQ0 t (mem_of_mem_erase ht))
