-- Adapted for Big O Speedrun from Word RAM 3SUM v2 (Apache-2.0). Relocated imports, Lean 4.33.1.
import Submission.BOne.CellSmall
import Submission.BOne.CellRAM

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

theorem Small.complete (q : Small ℚ) : ThreeList ∧ SingleList ∧ NativeSingle :=
  Comparison.complete (q.comparison (flat ℚ))

end BOne.Cell
