import Submission.Face.LogBounds

/-! Explicit logarithm witnesses for Binomial. Each numerical obligation
is discharged in its own declaration. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 5800
namespace Face.Certs
open Face.LogBounds

theorem near_row8_0 : Near (1/256) (-8.000000000000000) := by
  apply certify (-8) (0)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_row8_1 : Near (1/32) (-5.000000000000000) := by
  apply certify (-5) (0)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_row8_2 : Near (7/64) (-3.192645077942396) := by
  apply certify (-3) (-1/15)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_row8_3 : Near (7/32) (-2.192645077942396) := by
  apply certify (-2) (-1/15)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_row8_4 : Near (35/128) (-1.870716983055034) := by
  apply certify (-2) (3/67)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_row6_0 : Near (1/64) (-6.000000000000000) := by
  apply certify (-6) (0)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_row6_1 : Near (3/32) (-3.415037499278844) := by
  apply certify (-3) (-1/7)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_row6_2 : Near (15/64) (-2.093109404391481) := by
  apply certify (-2) (-1/31)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_row6_3 : Near (5/16) (-1.678071905112638) := by
  apply certify (-2) (1/9)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_row4_0 : Near (1/16) (-4.000000000000000) := by
  apply certify (-4) (0)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_row4_1 : Near (1/4) (-2.000000000000000) := by
  apply certify (-2) (0)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_row4_2 : Near (3/8) (-1.415037499278844) := by
  apply certify (-1) (-1/7)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_row3_0 : Near (1/8) (-3.000000000000000) := by
  apply certify (-3) (0)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_row3_1 : Near (3/8) (-1.415037499278844) := near_row4_2

end Face.Certs
