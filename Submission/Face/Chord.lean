import Submission.Face.Metric

/-! A finite-point proof of the comparison used for moving a vertex.
The auxiliary trial point on BC is chosen with masses v/R_B and w/R_C.
No differentiability of the metric or of a choice of center is used. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Face

variable {X : Type*} [MetricSpace X]

private theorem weighted_point (H : HasChords X) (B C : X) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    ∃ y : X, (r+s) * (r * dist y B ^ 2 + s * dist y C ^ 2) =
      r*s * dist B C ^ 2 := by
  have hp := add_pos hr hs
  have ht : s/(r+s) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  obtain ⟨y, hB, hC, _⟩ := H B C (s/(r+s)) (by positivity) ht
  refine ⟨y, ?_⟩
  rw [hB, hC]
  field_simp
  <;> ring

private theorem tangent_bound {r x y z d t : ℝ} (hr : 0 ≤ r)
    (h : z^2 ≤ (1-t)*x^2 + t*y^2 - t*(1-t)*d^2) :
    2*(r*x)*(z-x) ≤ r*t*(y^2-x^2-(1-t)*d^2) := by
  linarith only [mul_le_mul_of_nonneg_left h hr, mul_nonneg hr (sq_nonneg (z-x))]

namespace Sites
variable (T : Sites X)

/-- Test the minimum against the segment joining o to an arbitrary y. -/
theorem first_variation (H : HasChords X) {o : X} {u r s : ℝ}
    (hu : 0 ≤ u) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hmin : ∀ z, T.cost u (r * dist o T.B) (s * dist o T.C) o ≤
      T.cost u (r * dist o T.B) (s * dist o T.C) z) (y : X) :
    r * (dist o T.B ^ 2 - dist y T.B ^ 2) +
    s * (dist o T.C ^ 2 - dist y T.C ^ 2) + (r+s) * dist o y ^ 2 ≤
    2*u * dist o y := by
  apply drop_error (k := (r+s) * dist o y ^ 2) (by positivity)
  intro t ht ht'
  obtain ⟨z, hzo, _, cn⟩ := H o y t ht.le ht'
  have ta := dist_triangle z o T.A
  rw [hzo] at ta
  have ma := mul_le_mul_of_nonneg_left ta hu
  have mb := tangent_bound hr (cn T.B)
  have mc := tangent_bound hs (cn T.C)
  have mn := hmin z
  unfold cost at mn
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [ma,mb,mc,mn]

/-- Clear the two radii in the comparison; this is also the case split that
prevents division by zero when the weighted minimum is an endpoint. -/
private theorem clear_radii {u v w x y D : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hh : (v/x + w/y) * (v/x*x^2 + w/y*y^2) - (v/x)*(w/y)*D^2 ≤ u^2) :
    v*w*(x^2+y^2) + (v^2+w^2-u^2)*x*y ≤ v*w*D^2 := by
  have h1 := mul_le_mul_of_nonneg_left hh (mul_pos hx hy).le
  have he : (x*y) * ((v/x + w/y) * (v/x*x^2 + w/y*y^2) - (v/x)*(w/y)*D^2) =
      v*w*(x^2+y^2)+(v^2+w^2)*x*y-v*w*D^2 := by
    field_simp
    <;> ring
  rw [he] at h1
  linarith only [h1]

/-- The angular comparison in denominator-free form. It holds even for
weights which do not form a nondegenerate Euclidean triangle. -/
theorem angle (H : HasChords X) {o : X} {u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 < v) (hw : 0 < w)
    (hmin : ∀ z, T.cost u v w o ≤ T.cost u v w z) :
    v*w*(dist o T.B ^ 2 + dist o T.C ^ 2) +
      (v^2+w^2-u^2) * dist o T.B * dist o T.C ≤ v*w * dist T.B T.C ^ 2 := by
  by_cases hx : dist o T.B = 0
  · obtain rfl := dist_eq_zero.mp hx
    simp
  by_cases hy : dist o T.C = 0
  · obtain rfl := dist_eq_zero.mp hy
    simp [dist_comm T.C T.B]
  have hx' : 0 < dist o T.B := lt_of_le_of_ne dist_nonneg (Ne.symm hx)
  have hy' : 0 < dist o T.C := lt_of_le_of_ne dist_nonneg (Ne.symm hy)
  let r := v / dist o T.B
  let s := w / dist o T.C
  have hr : 0 < r := div_pos hv hx'
  have hs : 0 < s := div_pos hw hy'
  have rv : r * dist o T.B = v := div_mul_cancel₀ _ hx
  have sw : s * dist o T.C = w := div_mul_cancel₀ _ hy
  obtain ⟨y, hyc⟩ := weighted_point H T.B T.C hr hs
  have h := T.first_variation (o := o) H hu hr.le hs.le
    (by rw [rv, sw]; exact hmin) y
  apply clear_radii hx' hy'
  change (r+s) * (r * dist o T.B ^ 2 + s * dist o T.C ^ 2) -
      r*s * dist T.B T.C ^ 2 ≤ u^2
  linarith only [mul_le_mul_of_nonneg_left h (add_pos hr hs).le,
    hyc, sq_nonneg ((r+s) * dist o y - u)]

end Sites
end Face
