-- Adapted for Big O Speedrun from Word RAM 3SUM v2 (Apache-2.0). Relocated imports, Lean 4.33.1.
import Submission.BOne.CellFamily
import Submission.BOne.PositiveRAM
import Submission.BOne.GaussExact

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

theorem Exclusion.complete (q : Exclusion) :
    ThreeList ∧ SingleList ∧ NativeSingle :=
  Small.complete (Exclusion.small q (flat ℚ) Gauss.transform (Word3.prices ℚ))

end BOne.Cell
