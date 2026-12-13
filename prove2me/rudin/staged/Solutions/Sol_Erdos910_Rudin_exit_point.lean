import Mathlib
import Definitions.Def_Rudin_Continuum_Case2Tools
import Theorems.Thm_Erdos910_Rudin_exit_core

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {X : Type} [TopologicalSpace X]
theorem solution {g : ℝ → X} {a b : ℝ} (hg : ContinuousOn g (uIcc a b))
    {U O Sc : Set X} (hO : IsOpen O) (hUO : ∀ x ∈ uIcc a b, g x ∈ U ↔ g x ∈ O)
    (hSc : IsClosed Sc) (hcl : ∀ x ∈ uIcc a b, g x ∈ closure U → g x ∈ Sc → g x ∈ U)
    (ha : g a ∈ U) (haS : g a ∈ Sc) (hb : ¬ (g b ∈ U ∧ g b ∈ Sc)) :
    ∃ p ∈ uIcc a b, g p ∈ U ∧ g p ∉ Sc ∧ ∀ x ∈ uIcc a p, g x ∈ U := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hg hUO hcl
    obtain ⟨p, hp, h1, h2, h3⟩ := exit_core hab hg hO hUO hSc hcl ha haS hb
    refine ⟨p, by rw [uIcc_of_le hab]; exact hp, h1, h2, ?_⟩
    rw [uIcc_of_le hp.1]; exact h3
  · rw [uIcc_of_ge hba] at hg hUO hcl
    have hneg : ∀ x, x ∈ Icc (-a) (-b) ↔ -x ∈ Icc b a := fun x => by
      simp only [mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hg' : ContinuousOn (fun x => g (-x)) (Icc (-a) (-b)) :=
      hg.comp continuous_neg.continuousOn (fun x hx => (hneg x).1 hx)
    obtain ⟨p, hp, h1, h2, h3⟩ := exit_core (g := fun x => g (-x)) (by linarith) hg' hO
      (fun x hx => hUO _ ((hneg x).1 hx)) hSc (fun x hx => hcl _ ((hneg x).1 hx))
      (by simpa using ha) (by simpa using haS) (by simpa using hb)
    refine ⟨-p, by rw [uIcc_of_ge hba]; exact (hneg p).1 hp, h1, h2, ?_⟩
    rw [uIcc_of_ge (show -p ≤ a by linarith [hp.1])]
    intro x hx
    have := h3 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa using this
