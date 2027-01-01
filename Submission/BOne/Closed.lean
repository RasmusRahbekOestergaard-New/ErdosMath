-- Adapted for Big O Speedrun from Word RAM 3SUM v2 (Apache-2.0). Relocated imports, Lean 4.33.1.
import Submission.BOne.BendComplete
import Submission.BOne.CurvatureRAM

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 16384
namespace BOne.Verified
open Word3

/-! The finite Word RAM contracts. All geometric and rank
obligations are discharged inside the dependency tree. -/

theorem comparison : Cell.Comparison ℚ :=
  Cell.Small.comparison
    (Cell.Exclusion.small (Cell.Curvature.exclude Bend.curvature)
      (Cell.flat ℚ) Gauss.transform (Word3.prices ℚ)) (Cell.flat ℚ)

theorem sharp : Radial.Sharp ℚ :=
  Line.Lifted.sharp
    (Planar.Shadow.lifted (Cell.Comparison.shadow comparison (Cell.flat ℚ)))
    (Word3.prices ℚ)

theorem acute : AcuteBound :=
  CenterBound.acute (Tripod.center (Radial.cone sharp))

theorem rank : RankInput := ByFormat.input (AcuteBound.byFormat acute)

theorem checked : StrongThree := RankInput.checked rank

theorem three : ThreeList := StrongThree.meets checked
theorem single : SingleList := StrongThree.single checked
theorem native : NativeSingle := StrongThree.native checked

theorem complete : ThreeList ∧ SingleList ∧ NativeSingle :=
  Cell.Curvature.complete Bend.curvature

end BOne.Verified
