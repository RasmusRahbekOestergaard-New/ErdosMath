import Submission.Statement
import Submission.Dijkstra

/- Directed SSSP density specialization for n log^4 ; n log^4.
   The algorithm, the general density theorem and the proof of exact cost
   are Jerry Jiaheng Chen's (@CubeJerry), with Google Antigravity.
   Source https://github.com/CubeJerry/directed-sssp/tree/9485bd0c46bd960550907b6193b8364e22e7563a
   Only the choice of exponent and the corresponding instantiation are new here. -/

theorem Race.bound :
    BigOSpeedrun.DirectedSSSP.Bound
      ((1 : ℚ) / 1) ((4 : ℚ) / 1)
      ((1 : ℚ) / 1) ((4 : ℚ) / 1) ((0 : ℚ) / 1) := by
  simpa using HollowSSSP.bound_of_exact_cost
    HollowSSSP.hollow_dijkstra_exact_cost
    (HollowSSSP.polylog_density_bound 4 (by norm_num))
