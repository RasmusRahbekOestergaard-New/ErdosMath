import ElliottHalberstam

open ElliottHalberstam

#print axioms ElliottHalberstam.primeWindow_subset
#print axioms ElliottHalberstam.ehLevel_iff_primeWindow
#print axioms ElliottHalberstam.primeCut_le
#print axioms ElliottHalberstam.primeWindow_mem
#print axioms ElliottHalberstam.totient_mul_E_le_four
#print axioms ElliottHalberstam.ordinaryModuli_saving
#print axioms ElliottHalberstam.primeWindow_of_exceptional
#print axioms ElliottHalberstam.ehLevel_iff_exceptionalWeight
#print axioms ElliottHalberstam.fourth_sum_le_card_cube
#print axioms ElliottHalberstam.exceptional_sum_fourth_le
#print axioms ElliottHalberstam.ehLevel_of_criticalFourth
#print axioms ElliottHalberstam.criticalFourth_of_power
#print axioms ElliottHalberstam.ehLevel_of_fourthPower
#print axioms ElliottHalberstam.primeWindow_E_le
#print axioms ElliottHalberstam.exceptionalFourth_baseline
#print axioms ElliottHalberstam.baseline_meets_test_iff
#print axioms ElliottHalberstam.referenceLevel_EH
#print axioms ElliottHalberstam.level05005_iff_weight
#print axioms ElliottHalberstam.level05001_iff_weight
#print axioms ElliottHalberstam.level05005_of_fourth
#print axioms ElliottHalberstam.level05001_of_fourth
#print axioms ElliottHalberstam.level05001_of_level05005
#print axioms ElliottHalberstam.exceptionalWeight_mul_le_card
#print axioms ElliottHalberstam.many_exceptional_of_not_ehLevel

-- Unconditional reference level and fourth-moment benchmark.
example : EHLevel (49999 / 100000) := referenceLevel_EH

example : FourthPowerBound referenceLevel (1001 / 2000) (250003 / 100000) 5 := by
  intro A _
  refine ⟨55296, by norm_num, fun x hx ↦ ?_⟩
  rw [show (250003 / 100000 : ℝ) = 4 - 3 * referenceLevel by norm_num [referenceLevel]]
  exact exceptionalFourth_baseline (by norm_num) A hx

-- These statements are implications. Neither hypothesis is assumed globally.
example (h : FourthPowerBound referenceLevel (1001 / 2000) (24984 / 10000) 5) :
    EHLevel (1001 / 2000) := level05005_of_fourth (by norm_num) h

example (h : FourthPowerBound referenceLevel (5001 / 10000) (24996 / 10000) 5) :
    EHLevel (5001 / 10000) := level05001_of_fourth (by norm_num) h

-- A necessary obstruction if even the fallback level fails.
example (hf : ¬ EHLevel (5001 / 10000)) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, ∀ K > (0 : ℝ), ∃ x : ℕ, N < x ∧ 2 < x ∧
      K * (x : ℝ) ^ referenceLevel / Real.log x ^ (A + 1) <
        ((exceptionalModuli referenceLevel (5001 / 10000) A x).card : ℝ) :=
  many_exceptional_of_not_ehLevel (by norm_num [referenceLevel]) (by norm_num) hf
