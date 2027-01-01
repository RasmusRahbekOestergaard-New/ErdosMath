-- Adapted for Big O Speedrun from Word RAM 3SUM v2 (Apache-2.0). Relocated imports, Lean 4.33.1.
import Submission.BOne.CenterRAM
import Submission.BOne.ConeComparison

set_option autoImplicit true
noncomputable section
namespace BOne

theorem Tripod.complete (h : Tripod ℚ) :
    ThreeList ∧ SingleList ∧ NativeSingle :=
  CenterBound.complete (Tripod.center h)

end BOne
