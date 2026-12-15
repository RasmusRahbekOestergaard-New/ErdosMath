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
#print axioms BrownOzawa.exists_cp_iff_choi_nonneg
#print axioms BrownOzawa.choiEquiv
#print axioms BrownOzawa.isCompletelyPositive_ofChoi_mul_star
#print axioms BrownOzawa.exists_cp_iff_hat_nonneg
#print axioms BrownOzawa.cstarMatrix_nonneg_iff
#print axioms BrownOzawa.GNSUniqueness.exists_ext_unitarilyEquivalent
#print axioms BrownOzawa.tendsto_cfc_mul_sub_mul_cfc
#print axioms BrownOzawa.tendsto_quasicentral_decomposition
#print axioms BrownOzawa.stinespring_unique
#print axioms BrownOzawa.IsOperatorSystem.norm_eq_map_one
#print axioms BrownOzawa.IsOperatorSystem.norm_eq_extension_nonneg
#print axioms BrownOzawa.IsOperatorSystem.exists_positive_extension
#print axioms BrownOzawa.IsOperatorSystem.exists_cp_extension
#print axioms BrownOzawa.IsNuclearMap.comp_left
#print axioms BrownOzawa.IsNuclearMap.comp_right
#print axioms BrownOzawa.IsNuclearMap.of_approx
#print axioms BrownOzawa.isNuclear_matrix
#print axioms BrownOzawa.isNuclear_continuousMap
#print axioms BrownOzawa.cstarMatrix_clm_nonneg_iff
#print axioms BrownOzawa.arveson_extension
#print axioms BrownOzawa.IsNuclear.of_starAlgEquiv
#print axioms BrownOzawa.isNuclear_of_comm
#print axioms BrownOzawa.IsNuclear.prod
