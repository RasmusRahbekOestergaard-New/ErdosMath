/- Transfer from the adaptive certificate for row-specific distributions. -/
import Submission.Chord.Adaptive
noncomputable section
namespace Boost.Chord.Mirror
set_option maxHeartbeats 6000000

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
  obtain ⟨a0,c0,r0,hr0,corner0,room0,ia0,ic0⟩ := hz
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
  exact ⟨r0,hr0,fit a0 c0 r0 hr0 corner0 room0 ia0 ic0⟩
#print axioms localTransfer

theorem retune (coupon : Coupon dims) : Selection newDims := by
  intro x y z hx hy hz
  have choice : (central.holds (x/z) (y/z) ∧ underLine (x/z) (y/z)) ∨ 0 ≤ poly newDims 0 x y z := by
    rcases outside x y z hx hy hz with h | h
    · by_cases b : underLine (x/z) (y/z)
      · exact Or.inl ⟨h,b⟩
      · exact Or.inr (triangle hz h b)
    · exact Or.inr (by simpa using h)
  rcases choice with ⟨h,b⟩ | h
  · exact ⟨dims,centralZone,dims_sound,localTransfer,zoneOfCell h b,coupon x y z hx hy hz⟩
  · refine ⟨newDims,fun _ _ _ => True,newSound,?_,trivial,Or.inl ⟨0,by simpa using h,Or.inl rfl⟩⟩
    intro s t r S T R i j k sn tn rn hs ht hr hT hR cop hi hj hk pi pk ei ek _
    right
    refine ⟨1,zero_le_one,by simp,?_⟩
    have hl := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) newDims.l)
    have hm := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) newDims.m)
    linarith
#print axioms retune
end Boost.Chord.Mirror
