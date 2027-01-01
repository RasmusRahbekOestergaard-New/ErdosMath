import Submission

example : EndStatement.ThreeSum.SolvedInTime ((453659029 : Rat) / 250000000) := by
  have eq : (453659029 : Rat) / 250000000 = 1814636116 / 1000000000 := by norm_num
  rw [eq]
  exact Race.bound

#print axioms Race.bound
