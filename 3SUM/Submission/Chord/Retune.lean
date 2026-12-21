/- Local geometric certificate for the revised prices. -/
import Submission.Chord.Placed
import Submission.Chord.LocalPrice
noncomputable section
namespace Boost.Chord.Mirror
set_option maxHeartbeats 6000000

def centralZone (S T R : ℝ) :=
  918/1000 ≤ S ∧ 918/1000 ≤ R ∧ 15/100 ≤ T ∧ T ≤ 30/100

theorem zoneOfCell {x y : ℝ} (h : central.holds x y) :
    centralZone (sides x y 1) (sides y 1 x) (sides 1 x y) := by
  norm_num [central,Cell.holds,coord] at h
  obtain ⟨x₀,x₁,y₀,y₁⟩ := h
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  unfold centralZone sides
  refine ⟨?_,?_,?_,?_⟩
  · field_simp
    nlinarith [mul_nonneg (show 0 ≤ x-91/100 by linarith) (show 0 ≤ x+y by positivity)]
  · field_simp
    nlinarith [mul_nonneg (show 0 ≤ 111/100-x by linarith) (show 0 ≤ 166/1000-y by linarith)]
  · field_simp
    nlinarith [mul_nonneg (show 0 ≤ y-1/10 by linarith) hx.le, sq_nonneg (y-1/10)]
  · field_simp
    nlinarith [mul_nonneg (show 0 ≤ 166/1000-y by linarith) hx.le,
      mul_nonneg (show 0 ≤ 166/1000-y by linarith) (show 0 ≤ 166/1000+y by positivity)]

private def Corner (a c ρ : ℝ) :=
  0 ≤ (newDims.u:ℝ)^2-ρ^2*(dims.u:ℝ)^2 ∧
  0 ≤ (newDims.w:ℝ)^2-ρ^2*(dims.w:ℝ)^2 ∧
  ((newDims.u:ℝ)^2-ρ^2*(dims.u:ℝ)^2)*a +
    ((newDims.v:ℝ)^2-ρ^2*(dims.v:ℝ)^2) +
    ((newDims.w:ℝ)^2-ρ^2*(dims.w:ℝ)^2)*c ≤ 0

private theorem dual {i j k a c ρ : ℝ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (ha : j ≤ a*i) (hc : j ≤ c*k) (corner : Corner a c ρ) :
    (newDims.u:ℝ)^2/i+(newDims.v:ℝ)^2/j+(newDims.w:ℝ)^2/k ≤
      ρ^2*((dims.u:ℝ)^2/i+(dims.v:ℝ)^2/j+(dims.w:ℝ)^2/k) := by
  obtain ⟨u,w,ok⟩ := corner
  have x := mul_le_mul_of_nonneg_left ((div_le_iff₀ hi).mpr ha) u
  have z := mul_le_mul_of_nonneg_left ((div_le_iff₀ hk).mpr hc) w
  apply le_of_mul_le_mul_left _ hj
  have e : j*(1/j) = 1 := by field_simp
  simp only [div_eq_mul_inv] at x z e ⊢
  rw [one_mul] at e
  linarith only [x,z,ok,congrArg (fun u => (newDims.v:ℝ)^2*u) e,
    congrArg (fun u => ρ^2*(dims.v:ℝ)^2*u) e]


theorem localTransfer : Reprice dims newDims centralZone := by
  intro s t r S T R i j k sn tn rn hs ht hr hT hR cop hi hj hk pi pk ei ek hz
  obtain ⟨sl,rl,tl,tu⟩ := hz
  right
  have fit (a c ρ : ℝ) (hρ : 0 ≤ ρ) (corner : Corner a c ρ) (room : newDims.l*T+newDims.m*R+ρ*(dims.K-(dims.l*T+dims.m*R)) ≤ newDims.K)
      (ia : dims.b*(2*T-(S+T+R-2)) ≤ dims.a*(2*S-(S+T+R-2))*a)
      (ic : dims.b*(2*T-(S+T+R-2)) ≤ dims.c*(2*R-(S+T+R-2))*c) :
      (newDims.u:ℝ)^2/i+(newDims.v:ℝ)^2/j+(newDims.w:ℝ)^2/k ≤
        ρ^2*((dims.u:ℝ)^2/i+(dims.v:ℝ)^2/j+(dims.w:ℝ)^2/k) ∧
      newDims.l*t+newDims.m*r+ρ*(dims.K-(dims.l*T+dims.m*R)) ≤ newDims.K := by
    have pa : (0:ℝ) < dims.a := by norm_num [dims]
    have pc : (0:ℝ) < dims.c := by norm_num [dims]
    constructor
    · refine dual hi hj hk ?_ ?_ corner
      · apply le_of_mul_le_mul_left _ (mul_pos pa pi)
        rw [ei,← mul_assoc]; exact mul_le_mul_of_nonneg_right ia hi.le
      · apply le_of_mul_le_mul_left _ (mul_pos pc pk)
        rw [ek,← mul_assoc]; exact mul_le_mul_of_nonneg_right ic hk.le
    · exact le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))) le_rfl) room
  by_cases cut0 : T ≤ 20/100
  · refine ⟨9999999058/10000000000, by norm_num,
       fit (418/1000) (312/1000) _ (by norm_num) (by norm_num [Corner,dims,newDims]) ?_ ?_ ?_⟩ <;>
      norm_num only [dims,newDims,Nat.cast_ofNat] <;> linarith only [sl,rl,tl,tu,hR,cut0]
  by_cases cut1 : T ≤ 24/100
  · refine ⟨9999999064/10000000000, by norm_num,
       fit (474/1000) (354/1000) _ (by norm_num) (by norm_num [Corner,dims,newDims]) ?_ ?_ ?_⟩ <;>
      norm_num only [dims,newDims,Nat.cast_ofNat] <;> linarith only [sl,rl,tl,tu,hR,cut0,cut1]
  by_cases cut2 : T ≤ 28/100
  · refine ⟨9999999072/10000000000, by norm_num,
       fit (533/1000) (398/1000) _ (by norm_num) (by norm_num [Corner,dims,newDims]) ?_ ?_ ?_⟩ <;>
      norm_num only [dims,newDims,Nat.cast_ofNat] <;> linarith only [sl,rl,tl,tu,hR,cut0,cut1,cut2]
  refine ⟨9999999077/10000000000, by norm_num,
       fit (563/1000) (421/1000) _ (by norm_num) (by norm_num [Corner,dims,newDims]) ?_ ?_ ?_⟩ <;>
      norm_num only [dims,newDims,Nat.cast_ofNat] <;> linarith only [sl,rl,tl,tu,hR,cut0,cut1,cut2]

#print axioms localTransfer

theorem retune (coupon : Coupon dims) : Selection newDims := by
  intro x y z hx hy hz
  rcases outside x y z hx hy hz with h | h
  · exact ⟨dims,centralZone,dims_sound,localTransfer,zoneOfCell h,coupon x y z hx hy hz⟩
  · refine ⟨newDims,fun _ _ _ => True,newSound,?_,trivial,Or.inl ⟨0,by simpa using h,Or.inl rfl⟩⟩
    intro s t r S T R i j k sn tn rn hs ht hr hT hR cop hi hj hk pi pk ei ek _
    right
    refine ⟨1,zero_le_one,by simp,?_⟩
    have hl := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) newDims.l)
    have hm := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) newDims.m)
    linarith
#print axioms retune
end Boost.Chord.Mirror
