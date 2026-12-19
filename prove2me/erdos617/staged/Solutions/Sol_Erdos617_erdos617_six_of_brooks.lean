import Mathlib
import Definitions.Def_E617_Main
import Theorems.Thm_Erdos617_sum_dg_colours
import Theorems.Thm_Erdos617_least_colour

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

lemma dg_eq_card (v : V) (W : Finset V) : dg G v W = (W.filter (G.Adj v)).card := by
  rw [dg, Finset.card_filter]

lemma P_eq_sum (W : Finset V) : P G W = ∑ v ∈ W, dg G v W := rfl

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma dg_pos_of_adj {v y : V} {S : Finset V} (hy : y ∈ S) (h : G.Adj v y) : 1 ≤ dg G v S := by
  rw [dg_eq_card]; exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, h⟩⟩

end Erdos617
end

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

section colouring

variable {n k : ℕ} (χ : Sym2 (Fin n) → Fin k)

lemma sum_P_colours (W : Finset (Fin n)) :
    ∑ c : Fin k, P (colourGraph χ c) W = W.card * (W.card - 1) := by
  unfold P cr
  rw [Finset.sum_comm]
  calc ∑ x ∈ W, ∑ c : Fin k, dg (colourGraph χ c) x W = ∑ _x ∈ W, (W.card - 1) := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [sum_dg_colours, Finset.card_erase_of_mem hx]
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

end colouring

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
theorem solution (hB : BrooksSix) (χ : Sym2 (Fin 37) → Fin 6) :
    ∃ S : Finset (Fin 37), S.card = 7 ∧ ∃ c : Fin 6, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ s(x, y) ≠ c := by
  by_contra hno
  push Not at hno
  -- independence number at most six in every colour
  have hα : ∀ c, AlphaLe (colourGraph χ c) univ 6 := by
    intro c S _ hI
    by_contra h
    obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (s := S) (n := 7) (by omega)
    obtain ⟨x, hx, y, hy, hxy, hc⟩ := hno T hTc c
    exact hI x (hTS hx) y (hTS hy) hxy ((colourGraph_adj χ c x y).mpr ⟨hxy, hc⟩)
  -- every colour class is admissible
  have hAdm : ∀ c, Adm (colourGraph χ c) univ := by
    intro c S _ hSc
    have hsum := sum_P_colours χ S
    rw [hSc] at hsum
    have hge : ∀ c' ∈ (univ : Finset (Fin 6)).erase c, 2 ≤ P (colourGraph χ c') S := by
      intro c' _
      obtain ⟨x, hx, y, hy, hxy, hc⟩ := hno S hSc c'
      have hpair : ({x, y} : Finset (Fin 37)) ⊆ S := Finset.insert_subset hx
        (Finset.singleton_subset_iff.mpr hy)
      have h1 := Finset.sum_le_sum_of_subset (f := fun z => dg (colourGraph χ c') z S) hpair
      rw [Finset.sum_insert (by simpa using hxy), Finset.sum_singleton] at h1
      have hadj : (colourGraph χ c').Adj x y := (colourGraph_adj χ c' x y).mpr ⟨hxy, hc⟩
      have h2 := dg_pos_of_adj (G := colourGraph χ c') hy hadj
      have h3 := dg_pos_of_adj (G := colourGraph χ c') hx hadj.symm
      rw [P_eq_sum]; omega
    have h4 : 2 * 5 ≤ ∑ c' ∈ (univ : Finset (Fin 6)).erase c, P (colourGraph χ c') S := by
      calc 2 * 5 = ∑ _c' ∈ (univ : Finset (Fin 6)).erase c, 2 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
        _ ≤ _ := Finset.sum_le_sum hge
    have h5 := Finset.add_sum_erase (univ : Finset (Fin 6))
      (fun c' => P (colourGraph χ c') S) (Finset.mem_univ c)
    omega
  -- a least colour
  obtain ⟨c, hc⟩ : ∃ c, P (colourGraph χ c) univ ≤ 222 := by
    by_contra h
    push Not at h
    have hsum := sum_P_colours (k := 6) χ (univ : Finset (Fin 37))
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have : ∑ _c : Fin 6, 223 ≤ ∑ c : Fin 6, P (colourGraph χ c) univ :=
      Finset.sum_le_sum (fun c _ => h c)
    simp at this; omega
  exact least_colour hB (colourGraph χ c) (hAdm c) (hα c) hc
