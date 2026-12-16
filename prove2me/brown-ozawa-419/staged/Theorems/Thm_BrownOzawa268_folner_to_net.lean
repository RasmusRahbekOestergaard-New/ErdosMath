import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Definitions.Def_BrownOzawa_BrownOzawa268

open BrownOzawa268
open scoped ComplexOrder Matrix Classical
open Finset Filter Topology
variable {G : Type*} [Group G]

theorem BrownOzawa268.folner_to_net (h : Folner G) :
    ∃ u : (Finset G × ℕ) → G → ℂ,
      (∀ i, u i 1 = 1 ∧ (Function.support (u i)).Finite ∧ PositiveDefinite (u i)) ∧
      ∀ g, Tendsto (fun i => u i g) atTop (𝓝 1) := by sorry
