import Submission.Trial.Parameters
import Submission.Face.Center

/-! From an ordinary metric-cost interface to the new strict price.
The two external spectral inequalities and the representation of a tensor by
shared indices are hypotheses, not declarations of new axioms. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Face.Padded
variable {X : Type*} [MetricSpace X] (T : Sites X)

/-- The non-flat branch of the rectangular matrix multiplication price.
Specialized to the two coefficients in this candidate. -/
def FixedMatrix : Prop :=
    nu * dist T.A T.B + dist T.A T.C + xi * dist T.B T.C ≤ matrixFormula nu xi

/-- Private legs plus the two three-way diagonal costs at their semiperimeters. -/
def wires (o : X) : ℝ :=
  (width-header-freq) * dist o T.A + (width-freq) * dist o T.B +
  (outWidth-header) * dist o T.C +
  header * ((dist o T.A + dist o T.C + dist T.A T.C)/2) +
  freq * ((dist o T.A + dist o T.B + dist T.A T.B)/2)

theorem wires_eq (o : X) :
    wires T o = T.cost path.u path.v path.w o +
      b * dist T.A T.B + a * dist T.A T.C := by
  simp only [wires, Sites.cost, path, a, b]
  ring

theorem reduce_wires {P : ℝ} (hP : ∀ o, P ≤ wires T o) :
    P ≤ T.best path.u path.v path.w + b * dist T.A T.B + a * dist T.A T.C := by
  have h : P - a * dist T.A T.C - b * dist T.A T.B ≤ T.best path.u path.v path.w := by
    apply T.le_best
    intro o
    have e := hP o
    rw [wires_eq] at e
    linarith only [e]
  linarith only [h]

theorem move_and_absorb (H : HasChords X) (hc : T.HasCenters) (hm : FixedMatrix T) :
    T.best path.u path.v path.w + b * dist T.A T.B + a * dist T.A T.C ≤
      T.best edgeA edgeB edgeC + a * matrixFormula nu xi := by
  have ok := path_valid
  have step := path.transfer T ok H hc
  have hmono := T.best_mono (u := path.u) (v := Glide.leg path.v path.p path.s)
    (w := Glide.leg path.w path.q path.s)
    ok.u_pos.le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) le_rfl left_endpoint right_endpoint
  have res := T.absorb ok.u_pos.le (by norm_num [vUp] : 0 ≤ vUp)
    (by norm_num [wUp] : 0 ≤ wUp) residual_pos.le
  have mat := mul_le_mul_of_nonneg_left hm
    (by norm_num [a,header] : 0 ≤ a)
  change T.best path.u path.v path.w ≤
    T.best path.u (Glide.leg path.v path.p path.s) (Glide.leg path.w path.q path.s) +
      xi*a * dist T.B T.C at step
  change T.best path.u vUp wUp + residual * dist T.A T.B ≤ T.best edgeA edgeB edgeC at res
  have split : residual * dist T.A T.B = b * dist T.A T.B - nu*a * dist T.A T.B := by
    unfold residual
    ring
  rw [split] at res
  linarith only [step, hmono, res, mat]


theorem padded_price [CompleteSpace X] (H : HasChords X) (hm : FixedMatrix T)
    (hcap : ∃ o : X, edgeC * dist o T.C + edgeB * dist o T.A + edgeB * dist o T.B ≤
      2*edgeB^2 / Real.sqrt (4*edgeB^2-edgeC^2))
    {P : ℝ} (hP : ∀ o, P ≤ wires T o) : P < rankRate := by
  obtain ⟨o,ho⟩ := hcap
  obtain ⟨ha,hab,hbc,_⟩ := sorted
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have h := (reduce_wires T hP).trans (move_and_absorb T H (T.centers H) hm)
  have m := T.best_mono ha.le hb.le hc.le hab le_rfl le_rfl
  have bnd := T.best_le hb.le hb.le hc.le o
  unfold Sites.cost at bnd
  linarith only [h,m,bnd,ho,cap,matrix_cost]

end Face.Padded
