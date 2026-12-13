import ElliottHalberstam.LargeConductor

open ElliottHalberstam

/-! Run with `lake env lean Stage7Audit.lean` after building the project. -/

#print axioms ElliottHalberstam.primitiveWave_split
#print axioms ElliottHalberstam.smallConductorWave_le
#print axioms ElliottHalberstam.abs_EPrimitive_sub_ELarge_le
#print axioms ElliottHalberstam.sum_smallConductorMass_le
#print axioms ElliottHalberstam.smallConductorMass_saving
#print axioms ElliottHalberstam.sum_abs_EPrimitive_sub_ELarge_saving
#print axioms ElliottHalberstam.primitiveBound_iff_largeConductorBound
#print axioms ElliottHalberstam.ehLevelPsi_iff_largeConductor
#print axioms ElliottHalberstam.largeConductor_below_half
#print axioms ElliottHalberstam.elliottHalberstamConjecture_iff_largeConductor
#print axioms ElliottHalberstam.ELarge_nonneg
#print axioms ElliottHalberstam.largeConductorBound_iff_tail
#print axioms ElliottHalberstam.elliottHalberstamConjecture_iff_largeConductorTail

-- Empty cutoff, including modulus 1.
example (x : ℝ) : smallConductorMass x 0 1 = 0 := by
  simp [smallConductorMass]

-- A concrete estimate within the known range, with a nonzero cutoff.
example : LargeConductorBound (49 / 100) 10 5 :=
  largeConductor_below_half (by norm_num) (by norm_num) (by norm_num)

-- This is an equivalence. The right side is the remaining hypothesis.
example : ElliottHalberstamConjecture ↔
    ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → ∀ A : ℝ, 0 < A →
      ∃ B : ℝ, 0 < B ∧ LargeConductorTail (49 / 100) θ A B :=
  elliottHalberstamConjecture_iff_largeConductorTail (by norm_num)
