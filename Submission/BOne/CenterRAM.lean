-- Adapted for Big O Speedrun from Word RAM 3SUM v2 (Apache-2.0). Relocated imports, Lean 4.33.1.
import Submission.BOne.StarPrice
import Submission.BOne.AcuteRAM

set_option autoImplicit true
noncomputable section
namespace BOne

theorem CenterBound.complete (h : CenterBound ℚ) :
    ThreeList ∧ SingleList ∧ NativeSingle :=
  h.acute.complete

end BOne
