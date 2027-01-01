-- Adapted for Big O Speedrun from Word RAM 3SUM v2 (Apache-2.0). Relocated imports, Lean 4.33.1.
import Submission.Word3.ConePoly

set_option autoImplicit true

namespace Word3.Price

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 12000 in
theorem region0 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ P (x+3*y+9*z) (y+z) (2*y+6*z) := by
  unfold P D J A B K H T excess S den
  ring_nf
  positivity

end Word3.Price
