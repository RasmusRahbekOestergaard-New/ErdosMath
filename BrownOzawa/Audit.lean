import BrownOzawa

/-! Prints the axioms each main result depends on. Expected: `propext`, `Classical.choice`,
`Quot.sound` only. -/

#print axioms BrownOzawa.stinespring
#print axioms BrownOzawa.norm_map_le
#print axioms BrownOzawa.norm_toContinuousLinearMap
#print axioms BrownOzawa.schwarz
#print axioms BrownOzawa.map_mul_left_of_eq
#print axioms BrownOzawa.map_mul_right_of_eq
#print axioms BrownOzawa.multiplicativeDomain
#print axioms BrownOzawa.isClosed_multiplicativeDomain
