import Submission.Trial.Bridge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Face.Padded
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent
def tight : ℝ := 1.684996154
theorem tight_cap : 2*edgeB^2 / Real.sqrt (4*edgeB^2-edgeC^2) < tight - matrixCeil := by
  rw [edge_values.2.1,edge_values.2.2]
  unfold tight matrixCeil
  apply (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  norm_num

variable {X : Type} [MetricSpace X] (T : Sites X)
theorem tight_price [CompleteSpace X] (H : HasChords X) (hm : FixedMatrix T)
    (hcap : ∃ o : X, edgeC * dist o T.C + edgeB * dist o T.A + edgeB * dist o T.B ≤
      2*edgeB^2 / Real.sqrt (4*edgeB^2-edgeC^2))
    {P : ℝ} (hP : ∀ o, P ≤ wires T o) : P < tight := by
  obtain ⟨o,ho⟩ := hcap
  obtain ⟨ha,hab,hbc,_⟩ := sorted
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have h := (reduce_wires T hP).trans (move_and_absorb T H (T.centers H) hm)
  have m := T.best_mono ha.le hb.le hc.le hab le_rfl le_rfl
  have bnd := T.best_le hb.le hb.le hc.le o
  unfold Sites.cost at bnd
  linarith only [h,m,bnd,ho,tight_cap,matrix_cost]

end Face.Padded
