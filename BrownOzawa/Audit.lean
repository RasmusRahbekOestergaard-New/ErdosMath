import BrownOzawa

/-! Prints the axioms each main result depends on. Expected: `propext`, `Classical.choice`,
`Quot.sound` only. -/

#print axioms BrownOzawa.stinespring
#print axioms BrownOzawa.norm_map_le
#print axioms BrownOzawa.norm_toContinuousLinearMap
