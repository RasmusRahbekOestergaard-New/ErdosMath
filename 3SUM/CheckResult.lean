import Submission
theorem ThreeSum245ppm.checked : EndStatement.ThreeSum.SolvedInTime 1.81898961234 := by
  have he : (1.81898961234 : Rat) = 90949480617 / 50000000000 := by decide +kernel
  rw [he]
  exact Race.bound
#check Race.bound
#print axioms ThreeSum245ppm.checked
#print axioms Race.improves
