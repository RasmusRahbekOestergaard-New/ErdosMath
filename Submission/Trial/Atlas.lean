import Submission.Trial.Fixed
import Submission.Word3.Atlas
import Submission.OAI.LinearAlgebra.MatrixExponent.UpperBound
import Submission.OAI.LinearAlgebra.MatrixExponent.Rectangle.Support

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Face.Padded
open OAI.LinearAlgebra.MatrixExponent Spectral Word3
open scoped NNReal
variable {X : Type} [MetricSpace X]

/-- The three coordinates are C, A, B. No change of spectral point. -/
def sites (v : Fin 3 → X) : Sites X := ⟨v 1,v 2,v 0⟩

theorem atlas_matrix (A : Prices.Atlas ℚ X) (v : Fin 3 → X) (hv : A.price v 2 ≤ 1) :
    FixedMatrix (sites v) := by
  obtain ⟨d,f,hd,hf,he⟩ := Diagonal.ordinary A v
  have hd1 : d ≤ 1 := by
    rw [he, Tensor.values, map_ofNat, div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',
      mul_one] at hv
    exact hv
  -- Restriction to nonnegative values as in MatrixExponent/Rectangle/Profile/Pairing.
  have hn (B : Tensor ℚ (Fin 3)) : 0 ≤ f B := by simpa using hf (Tensor.zero_le B)
  let g : Rectangle.Point ℚ :=
    { toFun := fun B => ⟨f B, hn B⟩
      map_zero' := Subtype.ext (map_zero f)
      map_one' := Subtype.ext (map_one f)
      map_add' := fun a b => Subtype.ext (f.map_add a b)
      map_mul' := fun a b => Subtype.ext (f.map_mul a b) }
  have hg : Monotone g := hf
  have edge (i j : Fin 3) : dist (v i) (v j) = d * Rectangle.dist g i j :=
    (A.wire v i j).symm.trans (congrFun he _)
  have ub := Rectangle.discrete_bound ℚ 18253935000000 9787390000000 10719502852779
    (by decide) (by decide) (by decide)
  have hs := (Rectangle.score_le_exponent hg (by positivity) (by positivity)
    (by positivity)).trans ub
  unfold Rectangle.score at hs
  have h := mul_le_mul_of_nonneg_left hs hd
  unfold FixedMatrix sites
  dsimp only
  rw [dist_comm (v 1) (v 0),dist_comm (v 2) (v 0),edge,edge,edge]
  norm_num [nu,xi,matrixFormula] at h ⊢
  linarith only [hd1,h]
end Face.Padded
