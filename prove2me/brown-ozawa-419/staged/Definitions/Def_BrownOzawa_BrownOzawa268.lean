import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith

noncomputable section
namespace BrownOzawa268
open scoped ComplexOrder Matrix Classical
open Finset Filter Topology
variable {G : Type*} [Group G]

def tr (g : G) (F : Finset G) := F.map (Equiv.mulLeft g).toEmbedding

/-- One-sided Følner condition. For equal-size sets each side contributes
half the cardinality of the symmetric difference. -/
def Folner (G : Type*) [Group G] : Prop :=
  ∀ E : Finset G, ∀ ε : ℝ, 0 < ε → ∃ F : Finset G, F.Nonempty ∧
    ∀ g ∈ E, ((F \ tr g F).card : ℝ) < ε * F.card

def PositiveDefinite (u : G → ℂ) : Prop :=
  ∀ (n : ℕ) (g : Fin n → G), (Matrix.of fun i j => u ((g i)⁻¹ * g j)).PosSemidef

def overlap (F : Finset G) (g : G) : ℂ :=
  ↑(((F ∩ tr g F).card : ℝ) / (F.card : ℝ))

end BrownOzawa268

