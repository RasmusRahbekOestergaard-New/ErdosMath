-- Adapted for Big O Speedrun from Word RAM 3SUM v2 (Apache-2.0). Relocated imports, Lean 4.33.1.
import Submission.BOne.LineReduce
import Submission.BOne.BoundaryRAM

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 800000
open scoped Classical Topology
namespace BOne.Line
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter

theorem Lifted.complete (h : Lifted ℚ) :
    ThreeList ∧ SingleList ∧ NativeSingle :=
  Circle.Boundary.complete (Lifted.boundary h (Word3.prices ℚ))

end BOne.Line
