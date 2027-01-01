import Submission.Trial.Atlas
import Submission.BOne.StarPrice
import Submission.Word3.PlacementTheorem

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Face.Padded
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3
open scoped Classical NNReal
variable {X : Type} [MetricSpace X]

open Word3.Format

def rotate (v : Fin 3 → X) : Fin 3 → X := ![v 1,v 0,v 2]

theorem rotate_ok (A : Prices.Atlas ℚ X) (v : Fin 3 → X) (hv : A.price v 2 ≤ 1) :
    A.price (rotate v) 2 ≤ 1 := by
  rw [← Geom.cost_triple] at hv ⊢
  change Diagonal.cost A {v 1,v 0,v 2} ≤ 1
  rw [Finset.insert_comm]
  exact hv

/-- One 10^12-bit block in Close order A,C,B. The C-B link has dimension one. -/
def block : Tensor ℚ Word3.Format.Sites :=
  factor ℚ (three 0 1) 362954062000 *
  factor ℚ (three 0 2) 624013709743 *
  factor ℚ (three 1 2) 0 *
  factor ℚ (two 0) 260219104063 *
  factor ℚ (two 1) 1315943939972 *
  factor ℚ (two 2) 623173166063

theorem bill (A : Prices.Atlas ℚ X) (v : Fin 3 → X) (o : X) :
    A.price (marks v o) block ≤ 1000000000000 * wires (sites (rotate v)) o := by
  have h := (((((charge_three (Word3.prices ℚ) A v o 0 1 362954062000).mul
    (charge_three (Word3.prices ℚ) A v o 0 2 624013709743)).mul
    (charge_three (Word3.prices ℚ) A v o 1 2 0)).mul
    (charge_two A v o 0 260219104063)).mul
    (charge_two A v o 1 1315943939972)).mul (charge_two A v o 2 623173166063)
  refine h.2.trans ?_
  change _ ≤ 1000000000000 * wires (⟨v 0,v 2,v 1⟩ : Face.Sites X) o
  norm_num [wires,width,header,freq,outWidth]
  linarith

end Face.Padded
