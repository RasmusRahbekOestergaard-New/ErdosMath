import ElliottHalberstam

open ElliottHalberstam

#print axioms ElliottHalberstam.primitiveEnergy_nonneg
#print axioms ElliottHalberstam.characterDiagonal_nonneg
#print axioms ElliottHalberstam.diagonalRoot_nonneg
#print axioms ElliottHalberstam.primitiveEnergy_sieve
#print axioms ElliottHalberstam.primitiveEnergy_block
#print axioms ElliottHalberstam.primitiveEnergy_tail
#print axioms ElliottHalberstam.sum_characterDiagonal_le
#print axioms ElliottHalberstam.sum_diagonalRoot_sq_le
#print axioms ElliottHalberstam.diagonalRoot_saving
#print axioms ElliottHalberstam.unit_character_inner
#print axioms ElliottHalberstam.character_wave_parseval
#print axioms ElliottHalberstam.largeConductor_parseval
#print axioms ElliottHalberstam.induction_cost_le
#print axioms ElliottHalberstam.smallConductorMass_nonneg
#print axioms ElliottHalberstam.residueRMS_le
#print axioms ElliottHalberstam.residueRMS_saving
#print axioms ElliottHalberstam.exceptionalResidues_card
#print axioms ElliottHalberstam.trimmedError_saving
#print axioms ElliottHalberstam.norm_sum_sq_split
#print axioms ElliottHalberstam.largeConductorWave_sq
#print axioms ElliottHalberstam.offDiagonal_sandwich
#print axioms ElliottHalberstam.largeConductorTail_iff_offDiagonalTail
#print axioms ElliottHalberstam.ehLevelPsi_iff_offDiagonalTail
#print axioms ElliottHalberstam.elliottHalberstamConjecture_iff_offDiagonalTail

-- Concrete RMS and restricted-maximum estimates beyond one half.
example : ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
    ∑ q ∈ Finset.Icc 1 ⌊x ^ (9 / 10 : ℝ)⌋₊, residueRMS x q ≤ C * x / Real.log x ^ (5 : ℝ) :=
  residueRMS_saving (by norm_num) (by norm_num)

example : ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
    ∑ q ∈ Finset.Icc 1 ⌊x ^ (9 / 10 : ℝ)⌋₊, trimmedError x 3 q ≤ C * x / Real.log x ^ (5 : ℝ) :=
  trimmedError_saving (by norm_num) (by norm_num) (by norm_num)

-- Nontrivial interval strictly within the known range.
example : OffDiagonalTail (2 / 5) (49 / 100) 5 :=
  (ehLevelPsi_iff_offDiagonalTail (by norm_num) (by norm_num)).mp
    (bombieriVinogradovPsi _ (by norm_num)) _ (by norm_num)

-- Explicitly conditional at 0.5001.
example : EHLevelPsi (5001 / 10000) ↔
    ∀ A : ℝ, 0 < A → OffDiagonalTail (49 / 100) (5001 / 10000) A :=
  ehLevelPsi_iff_offDiagonalTail (by norm_num) (by norm_num)
