import Submission.Face.Chord

/-! A rational presentation of a straight displacement of a vertex.
The three old lengths are u,v,w. The projections onto the displacement
axis are p,q. A positive semidefinite residual Gram matrix allows the
displacement to leave the plane of the original triangle. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Face

structure Glide where
  u : ℝ
  v : ℝ
  w : ℝ
  p : ℝ
  q : ℝ
  s : ℝ

namespace Glide

def leg (v p t : ℝ) : ℝ := Real.sqrt (v^2 - p^2 + (p-t)^2)

def cross (L : Glide) : ℝ := (L.v^2 + L.w^2 - L.u^2)/2 - L.p*L.q

/-- Sufficient conditions for the particular segment used in the certificate.
The lower bound 1/2 on both moving lengths pays for uniform Taylor errors. -/
structure Valid (L : Glide) : Prop where
  u_pos : 0 < L.u
  v_pos : 0 < L.v
  w_pos : 0 < L.w
  length_pos : 0 < L.s
  p_gap : 1/2 + L.s ≤ L.p
  q_gap : 1/2 + L.s ≤ L.q
  pp : 0 < L.v^2 - L.p^2
  qq : 0 ≤ L.w^2 - L.q^2
  gram : L.cross^2 ≤ (L.v^2 - L.p^2)*(L.w^2 - L.q^2)

theorem leg_sq {v p : ℝ} (h : 0 ≤ v^2-p^2) (t : ℝ) :
    leg v p t ^ 2 = v^2-p^2+(p-t)^2 :=
  Real.sq_sqrt (add_nonneg h (sq_nonneg _))

theorem leg_zero {v : ℝ} (hv : 0 ≤ v) (p : ℝ) : leg v p 0 = v := by
  unfold leg
  rw [sub_zero, sub_add_cancel, Real.sqrt_sq hv]

theorem leg_bounds {v p s t : ℝ} (hv : 0 < v) (hp : 0 ≤ v^2-p^2)
    (hgap : 1/2+s ≤ p) (ht : 0 ≤ t) (hts : t ≤ s) :
    1/2 ≤ leg v p t ∧ leg v p t ≤ v := by
  constructor
  · have hpt : 1/2 ≤ p-t := by linarith only [hgap, hts]
    exact hpt.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left hp))
  · unfold leg
    apply (Real.sqrt_le_left hv.le).mpr
    have ha : 0 ≤ 2*p-t := by linarith only [hgap,ht,hts]
    linarith only [mul_nonneg ht ha]

/-- A scaled tangent inequality. It remains valid for arbitrary h. -/
private theorem leg_change {v p : ℝ} (hv : 0 ≤ v^2-p^2) (t h r b : ℝ)
    (hr : 0 ≤ r) (hb : r * leg v p t = b) :
    2 * b * (leg v p (t-h) - leg v p t) ≤
      2 * h * (p-t) * r + h^2 * r := by
  have H : (leg v p (t-h))^2 - (leg v p t)^2 = 2*h*(p-t)+h^2 := by
    rw [leg_sq hv, leg_sq hv]
    ring
  rw [← hb]
  linarith only [mul_nonneg hr (sq_nonneg (leg v p (t-h)-leg v p t)),
    congrArg (fun z : ℝ => r*z) H]

private theorem gram_nonneg {a b c : ℝ} (ha : 0 < a) (hc : c^2 ≤ a*b) (r s : ℝ) :
    0 ≤ a*r^2 + 2*c*r*s + b*s^2 := by
  apply (mul_le_mul_iff_right₀ ha).mp
  linarith only [sq_nonneg (a*r+c*s),
    mul_le_mul_of_nonneg_right hc (sq_nonneg s)]

variable (L : Glide)

theorem projection (ok : L.Valid) (t r s : ℝ) :
    ((L.p-t)*r+(L.q-t)*s)^2 ≤
      (r*leg L.v L.p t)^2 + (s*leg L.w L.q t)^2 +
      ((leg L.v L.p t)^2+(leg L.w L.q t)^2-L.u^2)*r*s := by
  have h := gram_nonneg ok.pp ok.gram r s
  unfold cross at h
  rw [mul_pow r, mul_pow s, leg_sq ok.pp.le, leg_sq ok.qq]
  linarith only [h]

private theorem cancel_angle {v w u b c d r s : ℝ}
    (hv : 0 < v) (hw : 0 < w) (hb : r*v=b) (hc : s*w=c)
    (ha : v*w*(b^2+c^2)+(v^2+w^2-u^2)*b*c ≤ v*w*d^2) :
    (r*v)^2+(s*w)^2+(v^2+w^2-u^2)*r*s ≤ d^2 := by
  rw [← hb, ← hc] at ha
  apply (mul_le_mul_iff_right₀ (mul_pos hv hw)).mp
  linarith only [ha]

private theorem mass_bound {v b r M : ℝ} (hv : 1/2 ≤ v) (hr : 0 ≤ r)
    (he : r*v=b) (hb : v*b ≤ M) : r ≤ 4*M := by
  have hv2 : 1/4 ≤ v^2 := by
    linarith only [sq_nonneg (v-1/2),hv]
  rw [← he] at hb
  linarith only [mul_le_mul_of_nonneg_left hv2 hr, hb]

variable {X : Type*} [MetricSpace X] (T : Sites X)

def energy (t : ℝ) : ℝ := T.best L.u (leg L.v L.p t) (leg L.w L.q t)
def budget : ℝ := 4*(L.v * dist T.A T.B + L.w * dist T.A T.C)

theorem increment (ok : L.Valid) (H : HasChords X) (Hmin : T.HasCenters)
    {t h : ℝ} (ht : 0 ≤ t) (hts : t ≤ L.s) (hh : 0 ≤ h) :
    L.energy T (t-h) ≤ L.energy T t + h * dist T.B T.C + h^2 * L.budget T := by
  let v := leg L.v L.p t
  let w := leg L.w L.q t
  have bv : 1/2 ≤ v ∧ v ≤ L.v := leg_bounds ok.v_pos ok.pp.le ok.p_gap ht hts
  have bw : 1/2 ≤ w ∧ w ≤ L.w := leg_bounds ok.w_pos ok.qq ok.q_gap ht hts
  have hv : 0 < v := lt_of_lt_of_le (by norm_num) bv.1
  have hw : 0 < w := lt_of_lt_of_le (by norm_num) bw.1
  obtain ⟨o, ho⟩ := Hmin L.u v w ok.u_pos hv hw
  have hm : ∀ y, T.cost L.u v w o ≤ T.cost L.u v w y :=
    fun y => ho.le.trans (T.best_le ok.u_pos.le hv.le hw.le y)
  let r := dist o T.B / v
  let s := dist o T.C / w
  have hr : 0 ≤ r := div_nonneg dist_nonneg hv.le
  have hs : 0 ≤ s := div_nonneg dist_nonneg hw.le
  have rb : r*v = dist o T.B := div_mul_cancel₀ _ hv.ne'
  have sc : s*w = dist o T.C := div_mul_cancel₀ _ hw.ne'
  have hangle := T.angle H ok.u_pos.le hv hw hm
  have slope_sq := (L.projection ok t r s).trans (cancel_angle hv hw rb sc hangle)
  have slope : (L.p-t)*r + (L.q-t)*s ≤ dist T.B T.C := by
    by_contra hbad
    have gt := lt_of_not_ge hbad
    have pos : 0 < (L.p-t)*r + (L.q-t)*s + dist T.B T.C :=
      add_pos_of_pos_of_nonneg (lt_of_le_of_lt dist_nonneg gt) dist_nonneg
    linarith only [mul_pos (sub_pos.mpr gt) pos, slope_sq]
  let M := L.v * dist T.A T.B + L.w * dist T.A T.C
  have hc : T.cost L.u v w o ≤ M := by
    refine (hm T.A).trans ?_
    simp only [Sites.cost, dist_self, mul_zero, zero_add]
    exact add_le_add (mul_le_mul_of_nonneg_right bv.2 dist_nonneg)
      (mul_le_mul_of_nonneg_right bw.2 dist_nonneg)
  have h₁ : 0 ≤ L.u * dist o T.A := mul_nonneg ok.u_pos.le dist_nonneg
  have h₂ : 0 ≤ v * dist o T.B := mul_nonneg hv.le dist_nonneg
  have h₃ : 0 ≤ w * dist o T.C := mul_nonneg hw.le dist_nonneg
  unfold Sites.cost at hc
  have rm : r ≤ 4*M := mass_bound bv.1 hr rb (by linarith only [hc,h₁,h₃])
  have sm : s ≤ 4*M := mass_bound bw.1 hs sc (by linarith only [hc,h₁,h₂])
  have lv := leg_change ok.pp.le t h r (dist o T.B) hr rb
  have lw := leg_change ok.qq t h s (dist o T.C) hs sc
  change T.best L.u (leg L.v L.p (t-h)) (leg L.w L.q (t-h)) ≤
    T.best L.u v w + h * dist T.B T.C + h^2 * (4*M)
  rw [← ho]
  refine (T.best_le ok.u_pos.le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) o).trans ?_
  unfold Sites.cost
  dsimp only [v,w]
  unfold leg at lv lw ⊢
  linarith only [lv,lw,mul_le_mul_of_nonneg_left slope hh,
    mul_le_mul_of_nonneg_left rm (sq_nonneg h),mul_le_mul_of_nonneg_left sm (sq_nonneg h)]

/-- One displacement replaces the entire chain of infinitesimal weight changes. -/
theorem transfer (ok : L.Valid) (H : HasChords X) (Hmin : T.HasCenters) :
    T.best L.u L.v L.w ≤
      T.best L.u (leg L.v L.p L.s) (leg L.w L.q L.s) + L.s * dist T.B T.C := by
  have hk : 0 ≤ L.budget T := mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg ok.v_pos.le dist_nonneg) (mul_nonneg ok.w_pos.le dist_nonneg))
  have h := subdivide (L.energy T) (d := dist T.B T.C) ok.length_pos hk
    (fun x t hx ht hxt => by
      have step := L.increment T ok H Hmin (add_nonneg hx ht) hxt ht
      rw [add_sub_cancel_right] at step
      exact step)
  unfold energy at h
  rw [leg_zero ok.v_pos.le, leg_zero ok.w_pos.le] at h
  exact h

end Glide
end Face
