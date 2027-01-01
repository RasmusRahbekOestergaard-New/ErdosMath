-- Adapted for Big O Speedrun from Word RAM 3SUM v2 (Apache-2.0). Relocated imports, Lean 4.33.1.
import Submission.BOne.CellExclude
import Submission.BOne.FamilyRAM

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

theorem Curvature.complete (q : Curvature) : ThreeList ∧ SingleList ∧ NativeSingle :=
  Exclusion.complete (Curvature.exclude q)

end BOne.Cell
