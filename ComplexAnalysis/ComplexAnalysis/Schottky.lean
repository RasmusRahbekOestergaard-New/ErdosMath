import Mathlib

/-!
Statement of Schottky's theorem, which is already proved on Prove2Me as
`MilnorDynamics.schottky_bound` (id `ad33741e-481a-4525-99b8-e0a869d94af0`). The proof lives there;
this file only restates it (with `sorry`) so that `ComplexAnalysis.Picard` builds locally, exactly as
the Prove2Me solutions import `Theorems.Thm_MilnorDynamics_schottky_bound`.
-/

open Filter Set

theorem MilnorDynamics.schottky_bound (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 1) →
      MapsTo g (Metric.ball 0 1) ({0, 1}ᶜ : Set ℂ) → ‖g 0‖ ≤ M →
      ∀ z : ℂ, ‖z‖ ≤ r → ‖g z‖ ≤ C := by sorry
