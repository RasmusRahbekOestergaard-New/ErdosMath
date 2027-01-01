-- Adapted for Big O Speedrun from Word RAM 3SUM v2 (Apache-2.0). Relocated imports, Lean 4.33.1.
import Submission.BOne.Acute
import Submission.BOne.SingleProgram

/-! The mathematical premise in the original dimension order and
its precise consequences for the two Word RAM tasks. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
namespace BOne

theorem AcuteBound.byFormat (h : AcuteBound) : ByFormat :=
  fun _ _ _ _ T => h.specialize T.design T.group

theorem AcuteBound.complete (h : AcuteBound) :
    ThreeList ∧ SingleList ∧ NativeSingle :=
  h.byFormat.input.complete

end BOne
