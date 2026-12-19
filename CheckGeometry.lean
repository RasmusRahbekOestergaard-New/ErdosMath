import Mathlib
noncomputable section
namespace Boost.Chord


structure Rates where
  a : ℕ
  b : ℕ
  c : ℕ
  l : ℕ
  m : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  K : ℕ
  deriving Repr



set_option maxHeartbeats 2400000

/-- A change of coefficients can use B directly or keep the old variance
witness. In the latter case ρ bounds the ratio of weighted dual norms. -/
def Reprice (h h' : Rates) : Prop :=
  ∀ s t r S T R i j k : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ r →
    s ≤ S → t ≤ T → r ≤ R → T ≤ 1 → R ≤ 1 →
    (∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      4*(y*z*s+z*x*t+x*y*r) ≤ (x+y+z)^2) →
    0 < i → 0 < j → 0 < k →
    (0 < 2*S-(S+T+R-2)) → (0 < 2*R-(S+T+R-2)) →
    h.a*(2*S-(S+T+R-2))*j = h.b*(2*T-(S+T+R-2))*i →
    h.c*(2*R-(S+T+R-2))*j = h.b*(2*T-(S+T+R-2))*k →
    h'.l*t+h'.m*r+(h'.u*r+h'.w*s) ≤ h'.K ∨
    ∃ ρ : ℝ, 0 ≤ ρ ∧
      (h'.u:ℝ)^2/i+(h'.v:ℝ)^2/j+(h'.w:ℝ)^2/k ≤
        ρ^2*((h.u:ℝ)^2/i+(h.v:ℝ)^2/j+(h.w:ℝ)^2/k) ∧
      h'.l*t+h'.m*r+ρ*(h.K-(h.l*T+h.m*R)) ≤ h'.K


end Boost.Chord
namespace Boost.Chord.Mirror
def dims : Rates := ⟨48496810479900004911604560122803242293810716433235326746423883951684706074515898645748238271,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,64930437807902667833666181458567888013692955582751005049734296260783098171627819532363259259,26679226074525444508626145717731970432001336170316200239096371108874154653732292438724229882,20419076939882174833533485873078866263278783200074962705574915056959495504298454631172037640,69334493271559850076232016579888859373948743003236830008763934092484083240060194914100948396,140263797486593429629043192894995313632382933555931361289402532239570112349864101460157642377,89753570211442024909765502452967725637227526203311792714338849149443578744358649545272986036,161406105866501410911279372595433541288684984458591896268755411247831850616374551752128301012⟩
end Boost.Chord.Mirror
noncomputable section
namespace Boost.Chord.Mirror

set_option maxHeartbeats 4000000

def newDims : Rates := ⟨48496810479900004911604560122803242293810716433235326746423883951684706074515898645748238271,100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,64930437807902667833666181458567888013692955582751005049734296260783098171627819532363259259,26679221644525444508626145717731970432001336170316200239096371108874154653732292438724229882,20419076939882174833533485873078866263278783200074962705574915056959495504298454631172037640,69334488841559850076232016579888859373948743003236830008763934092484083240060194914100948396,140263782866593429629043192894995313632382933555931361289402532239570112349864101460157642377,89753565781442024909765502452967725637227526203311792714338849149443578744358649545272986036,161406092795501410911279372595433541288684984458591896268755411247831850616374551752128301012⟩

/-- Test the new linear cost on the actual sides. If this fails, its
negation is an additional linear constraint for the next norm estimate. -/
private def Room (t r ρ : ℝ) :=
  newDims.l*t+newDims.m*r+ρ*(dims.K-(dims.l*t+dims.m*r)) ≤ newDims.K

/-- The difference of squared norms, multiplied by j, is affine in
j/i and j/k. Check the upper corner of a rectangle containing the ratios. -/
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

theorem retune : Reprice dims newDims := by
  intro s t r S T R i j k sn tn rn hs ht hr _hT hR cop hi hj hk pi pk ei ek
  by_cases small : newDims.l*t+newDims.m*r+(newDims.u*r+newDims.w*s) ≤ (newDims.K:ℝ)
  · exact .inl small
  right
  by_cases loose : t+1/100000 ≤ T
  · refine ⟨1,zero_le_one,?_,?_⟩
    · simp only [one_pow,one_mul]
      exact add_le_add (add_le_add (div_le_div_of_nonneg_right (by norm_num [dims,newDims]) hi.le)
        (div_le_div_of_nonneg_right (by norm_num [dims,newDims]) hj.le))
        (div_le_div_of_nonneg_right (by norm_num [dims,newDims]) hk.le)
    · norm_num only [dims,newDims,Nat.cast_ofNat]
      linarith only [loose,hr,tn]
  have big : (161406 : ℝ)/100000 ≤
      (897536/1000000)*(s+r)+(266793/1000000)*t := by
    norm_num only [newDims,Nat.cast_ofNat] at small
    linarith only [small,sn,rn,tn]
  have mid := cop 4 5 4 (by norm_num) (by norm_num) (by norm_num)
  have left := cop 35 39 25 (by norm_num) (by norm_num) (by norm_num)
  have right := cop 25 39 35 (by norm_num) (by norm_num) (by norm_num)
  have s1 := cop 0 1 1 (by norm_num) (by norm_num) (by norm_num)
  have r1 := hr.trans hR
  have fit (a c ρ : ℝ) (hρ : 0 ≤ ρ) (corner : Corner a c ρ) (room : Room t r ρ)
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
    · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (add_le_add (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))) _) hρ)) room
  by_cases h0 : Room t r (999999918637/1000000000000)
  · refine ⟨(999999918637/1000000000000),by norm_num,fit (16268/10000) (12151/10000) _ (by norm_num)
      (by norm_num [Corner,dims,newDims]) h0 ?_ ?_⟩ <;>
      norm_num only [dims,Nat.cast_ofNat] <;>
      linarith only [hs,hr,loose,big,mid,left,right,tn,s1,r1]
  norm_num only [Room,dims,newDims,Nat.cast_ofNat] at h0
  by_cases h1 : Room t r (999999917242/1000000000000)
  · refine ⟨(999999917242/1000000000000),by norm_num,fit (16268/10000) (10218/10000) _ (by norm_num)
      (by norm_num [Corner,dims,newDims]) h1 ?_ ?_⟩ <;>
      norm_num only [dims,Nat.cast_ofNat] <;>
      linarith only [hs,hr,loose,big,mid,left,right,tn,s1,r1,h0]
  norm_num only [Room,dims,newDims,Nat.cast_ofNat] at h1
  by_cases h2 : Room t r (999999916179/1000000000000)
  · refine ⟨(999999916179/1000000000000),by norm_num,fit (16268/10000) (8850/10000) _ (by norm_num)
      (by norm_num [Corner,dims,newDims]) h2 ?_ ?_⟩ <;>
      norm_num only [dims,Nat.cast_ofNat] <;>
      linarith only [hs,hr,loose,big,mid,left,right,tn,s1,r1,h1]
  norm_num only [Room,dims,newDims,Nat.cast_ofNat] at h2
  by_cases h3 : Room t r (999999915479/1000000000000)
  · refine ⟨(999999915479/1000000000000),by norm_num,fit (16268/10000) (7995/10000) _ (by norm_num)
      (by norm_num [Corner,dims,newDims]) h3 ?_ ?_⟩ <;>
      norm_num only [dims,Nat.cast_ofNat] <;>
      linarith only [hs,hr,loose,big,mid,left,right,tn,s1,r1,h2]
  norm_num only [Room,dims,newDims,Nat.cast_ofNat] at h3
  by_cases h4 : Room t r (999999915050/1000000000000)
  · refine ⟨(999999915050/1000000000000),by norm_num,fit (16268/10000) (7487/10000) _ (by norm_num)
      (by norm_num [Corner,dims,newDims]) h4 ?_ ?_⟩ <;>
      norm_num only [dims,Nat.cast_ofNat] <;>
      linarith only [hs,hr,loose,big,mid,left,right,tn,s1,r1,h3]
  norm_num only [Room,dims,newDims,Nat.cast_ofNat] at h4
  by_cases h5 : Room t r (999999914519/1000000000000)
  · refine ⟨(999999914519/1000000000000),by norm_num,fit (15484/10000) (7155/10000) _ (by norm_num)
      (by norm_num [Corner,dims,newDims]) h5 ?_ ?_⟩ <;>
      norm_num only [dims,Nat.cast_ofNat] <;>
      linarith only [hs,hr,loose,big,mid,left,right,tn,s1,r1,h4]
  norm_num only [Room,dims,newDims,Nat.cast_ofNat] at h5
  by_cases h6 : Room t r (999999913731/1000000000000)
  · refine ⟨(999999913731/1000000000000),by norm_num,fit (14237/10000) (6734/10000) _ (by norm_num)
      (by norm_num [Corner,dims,newDims]) h6 ?_ ?_⟩ <;>
      norm_num only [dims,Nat.cast_ofNat] <;>
      linarith only [hs,hr,loose,big,mid,left,right,tn,s1,r1,h5]
  norm_num only [Room,dims,newDims,Nat.cast_ofNat] at h6
  by_cases h7 : Room t r (999999912524/1000000000000)
  · refine ⟨(999999912524/1000000000000),by norm_num,fit (12511/10000) (6116/10000) _ (by norm_num)
      (by norm_num [Corner,dims,newDims]) h7 ?_ ?_⟩ <;>
      norm_num only [dims,Nat.cast_ofNat] <;>
      linarith only [hs,hr,loose,big,mid,left,right,tn,s1,r1,h6]
  norm_num only [Room,dims,newDims,Nat.cast_ofNat] at h7
  by_cases h8 : Room t r (999999910589/1000000000000)
  · refine ⟨(999999910589/1000000000000),by norm_num,fit (10120/10000) (5189/10000) _ (by norm_num)
      (by norm_num [Corner,dims,newDims]) h8 ?_ ?_⟩ <;>
      norm_num only [dims,Nat.cast_ofNat] <;>
      linarith only [hs,hr,loose,big,mid,left,right,tn,s1,r1,h7]
  norm_num only [Room,dims,newDims,Nat.cast_ofNat] at h8
  have h9 : Room t r (999999907238/1000000000000) := by
    norm_num only [Room,dims,newDims,Nat.cast_ofNat]
    linarith only [tn,r1]
  · refine ⟨(999999907238/1000000000000),by norm_num,fit (6816/10000) (3748/10000) _ (by norm_num)
      (by norm_num [Corner,dims,newDims]) h9 ?_ ?_⟩ <;>
      norm_num only [dims,Nat.cast_ofNat] <;>
      linarith only [hs,hr,loose,big,mid,left,right,tn,s1,r1,h8]

end Boost.Chord.Mirror

#print axioms Boost.Chord.Mirror.retune
