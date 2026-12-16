import Mathlib
import Definitions.Def_E528_Basic
import Theorems.Thm_Erdos528_IsBridge_append

section
open Finset Filter Topology

namespace Erdos528

variable {k : ℕ}

section Cut

variable {m n : ℕ}

end Cut

section Bridges

lemma left_append {m n : ℕ} (t : Fin m → Step k) (u : Fin n → Step k) :
    left (Fin.append t u) = t := by
  funext j; simp [left]

lemma right_append {m n : ℕ} (t : Fin m → Step k) (u : Fin n → Step k) :
    right (Fin.append t u) = u := by
  funext j; simp [right]

end Bridges

end Erdos528
end

open Finset Filter Topology
open Erdos528
variable {k : ℕ}
theorem solution (i : Fin k) (m n : ℕ) : b i m * b i n ≤ b i (m + n) := by
  unfold b
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => Fin.append p.1 p.2) ?_ ?_
  · rintro ⟨t, u⟩ h
    simp only [bridges, coe_product, coe_filter, mem_univ, true_and, Set.mem_prod,
      Set.mem_ofPred_eq] at h
    simpa [bridges] using h.1.append h.2
  · rintro ⟨t, u⟩ _ ⟨t', u'⟩ _ h
    simp only at h
    have h1 := left_append t u; have h2 := right_append t u
    rw [h] at h1 h2
    rw [left_append] at h1; rw [right_append] at h2
    rw [h1, h2]
