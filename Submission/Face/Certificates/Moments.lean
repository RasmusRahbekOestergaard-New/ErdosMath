import Submission.Face.LogBounds

/-! Explicit logarithm witnesses for Moments. Each numerical obligation
is discharged in its own declaration. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 5800
namespace Face.Certs
open Face.LogBounds

theorem near_sameNeg1 : Near (5/9) (-0.847996906554950) := by
  apply certify (-1) (1/19)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_sameNeg3 : Near (11/36) (-1.710493382805015) := by
  apply certify (-2) (1/10)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_sameNeg5 : Near (5/18) (-1.847996906554950) := by
  apply certify (-2) (1/19)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_sameNeg6 : Near (11/36) (-1.710493382805015) := near_sameNeg3

theorem near_diffNeg1 : Near (9650511031740712606615/24403169168889971563764) (-1.338391272803893) := by
  apply certify (-1) (-2551073552704273175267/21852095616185698388497)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_diffNeg3 : Near (13039832889210902114064893/46242671149578060415819872) (-1.826299354744346) := by
  apply certify (-2) (1479165101816387010109925/24600500676605417218019861)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_diffNeg5 : Near (60891502173946586320981/323706798356635927921056) (-2.410374855430453) := by
  apply certify (-2) (-20035197415212395659283/141818201763105568301245)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_diffNeg6 : Near (99480313031419846130535/659679288578618882173952) (-2.729281858130805) := by
  apply certify (-3) (17020401959092485858791/181940224103747206402279)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_samePos1 : Near (17/9) (0.917537839808027) := by
  apply certify (1) (-1/35)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_samePos3 : Near (41/9) (2.187627003175771) := by
  apply certify (2) (5/77)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_samePos5 : Near (49/9) (2.444784842672896) := by
  apply certify (2) (13/85)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_samePos6 : Near (41/9) (2.187627003175771) := near_samePos3

theorem near_diffPos1 : Near (15649351856675/1827752721309) (3.097960101936840) := by
  apply certify (3) (1027330086203/30271373627147)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_diffPos3 : Near (37900700746807/7311010885236) (2.374081717760139) := by
  apply certify (2) (8656657205863/67144744287751)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_diffPos5 : Near (625546232924/203083635701) (1.623042521926511) := by
  apply certify (2) (-23348538735/179735096966)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

theorem near_diffPos6 : Near (4299265293116/1827752721309) (1.234019237110691) := by
  apply certify (1) (321879925249/3977385367867)
  · norm_num
  · norm_num
  · norm_num [series, error, center, radius, eps, Finset.sum_range_succ]

end Face.Certs
