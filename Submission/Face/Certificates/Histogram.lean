import Submission.Face.LogBounds

/-! Explicit logarithm witnesses for Histogram. Each numerical obligation
is discharged in its own declaration. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 5800
namespace Face.Certs
open Face.LogBounds

theorem near_source1_0 : Near (1/2) (-1.000000000000000) := by
  apply certify (-1) (0)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_loss1_0 : Near (1) (0.000000000000000) := by
  apply certify (0) (0)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_source3_0 : Near (39232943/312500000) (-2.993718723596982) := by
  apply certify (-3) (170443/78295443)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_loss3_0 : Near (39232943/39062500) (0.006281276403018) := by
  apply certify (0) (170443/78295443)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_source3_1 : Near (117017057/312500000) (-1.417137350088026) := by
  apply certify (-1) (-39232943/273267057)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_loss3_1 : Near (117017057/117187500) (-0.002099850809182) := by
  apply certify (0) (-170443/234204557)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_source5_0 : Near (315724183/10000000000) (-4.985191421179626) := by
  apply certify (-5) (3224183/628224183)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_loss5_0 : Near (315724183/312500000) (0.014808578820374) := by
  apply certify (0) (3224183/628224183)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_source5_1 : Near (1565242989/10000000000) (-2.675541455740066) := by
  apply certify (-3) (315242989/2815242989)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_loss5_1 : Near (1565242989/1562500000) (0.002530449372571) := by
  apply certify (0) (2742989/3127742989)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_source5_2 : Near (779758207/2500000000) (-1.680829357647063) := by
  apply certify (-2) (154758207/1404758207)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_loss5_2 : Near (779758207/781250000) (-0.002757452534425) := by
  apply certify (0) (-1491793/1561008207)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_source6_0 : Near (39590803/2500000000) (-5.980618955551989) := by
  apply certify (-6) (528303/78653303)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_loss6_0 : Near (39590803/39062500) (0.019381044448011) := by
  apply certify (0) (528303/78653303)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_source6_1 : Near (94121917/1000000000) (-3.409325485253431) := by
  apply certify (-3) (-30878083/219121917)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_loss6_1 : Near (94121917/93750000) (0.005712014025413) := by
  apply certify (0) (371917/187871917)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_source6_2 : Near (1170837191/5000000000) (-2.094387616885004) := by
  apply certify (-2) (-79162809/2420837191)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_loss6_2 : Near (1170837191/1171875000) (-0.001278212493522) := by
  apply certify (0) (-1037809/2342712191)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_source6_3 : Near (389685809/1250000000) (-1.681544795240070) := by
  apply certify (-2) (77185809/702185809)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_loss6_3 : Near (389685809/390625000) (-0.003472890127432) := by
  apply certify (0) (-939191/780310809)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

end Face.Certs
