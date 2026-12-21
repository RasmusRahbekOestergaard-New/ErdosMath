import Mathlib
import Definitions.Def_E5_Covering

open Finset
open Erdos5
theorem solution (R L : Finset ℕ) (h : R.card ≤ L.card) :
    ∃ a : ℕ → ℕ, ∀ m ∈ R, ∃ p ∈ L, a p = m := by
  classical
  obtain ⟨f, hfL, hfinj⟩ : ∃ f : ℕ → ℕ, (∀ m ∈ R, f m ∈ L) ∧ Set.InjOn f R := by
    have : Fintype.card R ≤ Fintype.card L := by simpa using h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le this
    refine ⟨fun m => if hm : m ∈ R then (e ⟨m, hm⟩ : ℕ) else 0, fun m hm => ?_, ?_⟩
    · simp [hm]
    · intro m hm m' hm' hmm
      simp only [dif_pos (mem_coe.1 hm), dif_pos (mem_coe.1 hm')] at hmm
      simpa using e.injective (Subtype.ext hmm)
  refine ⟨fun p => if h : ∃ m ∈ R, f m = p then h.choose else 0, fun m hm => ⟨f m, hfL m hm, ?_⟩⟩
  have hex : ∃ m' ∈ R, f m' = f m := ⟨m, hm, rfl⟩
  simp only [dif_pos hex]
  exact hfinj (mem_coe.2 hex.choose_spec.1) (mem_coe.2 hm) hex.choose_spec.2
