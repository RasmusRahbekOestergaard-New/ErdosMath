import Submission.Close.Orbit.Prices

/-! Separate closed reductions keep the comparison table local.
Each row counts both signs against every new mask and shift. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Close.Orbit
open Close.Physical Close.Physical.Nine Finset
open Shape

private theorem row0 : Comparison 0 := by decide +kernel
private theorem row1 : Comparison 1 := by decide +kernel
private theorem row2 : Comparison 2 := by decide +kernel
private theorem row3 : Comparison 3 := by decide +kernel
private theorem row4 : Comparison 4 := by decide +kernel
private theorem row5 : Comparison 5 := by decide +kernel
private theorem row6 : Comparison 6 := by decide +kernel
private theorem row7 : Comparison 7 := by decide +kernel
private theorem row8 : Comparison 8 := by decide +kernel
private theorem row9 : Comparison 9 := by decide +kernel
private theorem row10 : Comparison 10 := by decide +kernel
private theorem row11 : Comparison 11 := by decide +kernel
private theorem row12 : Comparison 12 := by decide +kernel
private theorem row13 : Comparison 13 := by decide +kernel
private theorem row14 : Comparison 14 := by decide +kernel
private theorem row15 : Comparison 15 := by decide +kernel
private theorem row16 : Comparison 16 := by decide +kernel
private theorem row17 : Comparison 17 := by decide +kernel
private theorem row18 : Comparison 18 := by decide +kernel
private theorem row19 : Comparison 19 := by decide +kernel
private theorem row20 : Comparison 20 := by decide +kernel
private theorem row21 : Comparison 21 := by decide +kernel
private theorem row22 : Comparison 22 := by decide +kernel

theorem compare (i : Kind) : Comparison i := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22

theorem same (p : Bool) (a : Pattern) :
    (∑ r, value p (cross a a r)) * denominator true p (kind a.1) =
      9 * scale p * numerator true p (kind a.1) := by
  simpa only [cross,add_sub_cancel_right] using same_sum p a.1

theorem changed (p : Bool) (a : Pattern) (r : Plane) :
    (∑ b : Pattern, per b.1 * value p (cross a b r) * tilt p (kind b.1)) *
      denominator false p (kind a.1) =
      units * scale p * numerator false p (kind a.1) * tilt p (kind a.1) := by
  have e :
      (∑ b : Pattern, per b.1 * value p (cross a b r) * tilt p (kind b.1)) =
      ∑ j, ∑ v, per j * value p (dist a.1 j v) * tilt p (kind j) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => Fintype.sum_equiv (Equiv.subLeft (r+a.2)) _ _ fun _ => rfl
  rw [e]
  exact compare a.1 p

end Close.Orbit
