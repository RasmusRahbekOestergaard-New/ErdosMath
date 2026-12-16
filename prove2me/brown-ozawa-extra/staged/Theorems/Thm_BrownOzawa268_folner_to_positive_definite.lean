import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Definitions.Def_BrownOzawa_BrownOzawa268

open BrownOzawa268
open scoped ComplexOrder Matrix Classical
open Finset Filter Topology
variable {G : Type*} [Group G]

theorem BrownOzawa268.folner_to_positive_definite [Countable G] (h : Folner G) :
    ∃ u : ℕ → G → ℂ, (∀ n, u n 1 = 1 ∧ (Function.support (u n)).Finite ∧
      PositiveDefinite (u n)) ∧ ∀ g, Tendsto (fun n => u n g) atTop (𝓝 1) := by sorry
