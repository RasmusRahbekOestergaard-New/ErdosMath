/- Adaptive transfer for the row-specific schedule. -/
import Submission.Chord.Placed
import Submission.Chord.LocalPrice
noncomputable section
namespace Boost.Chord.Mirror
set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

def centralZone (S T R : ℝ) :=
  ∃ a c ρ : ℝ, 0 ≤ ρ ∧
  (0 ≤ (newDims.u:ℝ)^2-ρ^2*(dims.u:ℝ)^2 ∧
  0 ≤ (newDims.w:ℝ)^2-ρ^2*(dims.w:ℝ)^2 ∧
  ((newDims.u:ℝ)^2-ρ^2*(dims.u:ℝ)^2)*a +
    ((newDims.v:ℝ)^2-ρ^2*(dims.v:ℝ)^2) +
    ((newDims.w:ℝ)^2-ρ^2*(dims.w:ℝ)^2)*c ≤ 0) ∧
  newDims.l*T+newDims.m*R+ρ*(dims.K-(dims.l*T+dims.m*R)) ≤ newDims.K ∧
  dims.b*(2*T-(S+T+R-2)) ≤ dims.a*(2*S-(S+T+R-2))*a ∧
  dims.b*(2*T-(S+T+R-2)) ≤ dims.c*(2*R-(S+T+R-2))*c

def Valid {F : Type} [Field F] [LinearOrder F] (u v w h a c ρ : F) : Prop :=
  0 < u ∧ 0 < w ∧ 0 ≤ ρ ∧
  (0 ≤ (newDims.u:F)^2-ρ^2*(dims.u:F)^2 ∧
  0 ≤ (newDims.w:F)^2-ρ^2*(dims.w:F)^2 ∧
  ((newDims.u:F)^2-ρ^2*(dims.u:F)^2)*a +
    ((newDims.v:F)^2-ρ^2*(dims.v:F)^2) +
    ((newDims.w:F)^2-ρ^2*(dims.w:F)^2)*c ≤ 0) ∧
  (newDims.l:F) ≤ ρ*dims.l ∧ ρ*dims.m ≤ newDims.m ∧
  0 ≤ a ∧ 0 ≤ c ∧ dims.a*a ≤ (dims.b:F) ∧ dims.c*c ≤ (dims.b:F) ∧
  let S := 1-h/((u+h)*(u+1))
  let T := 1-u/((h+1)*(h+u))
  let R := 1-v*h/((1+v)*(1+h))
  let t := 1-v/((w+1)*(w+v))
  let r := 1-u*w/((1+u)*(1+w))
  newDims.l*t+newDims.m*r+ρ*(dims.K-(dims.l*t+dims.m*r)) ≤ newDims.K ∧
  dims.b*(2*T-(S+T+R-2)) ≤ dims.a*(2*S-(S+T+R-2))*a ∧
  dims.b*(2*T-(S+T+R-2)) ≤ dims.c*(2*R-(S+T+R-2))*c

theorem validCast {u v w h a c ρ : ℚ} (e : Valid u v w h a c ρ) :
    Valid (u:ℝ) v w h a c ρ := by
  unfold Valid at *
  dsimp only at *
  exact_mod_cast e

theorem sideMono {x y z X Y Z : ℝ} (px : 0 < x) (py : 0 < Y) (pz : 0 < Z)
    (hx : x ≤ X) (hy : Y ≤ y) (hz : Z ≤ z) : sides x y z ≤ sides X Y Z := by
  have pX := px.trans_le hx
  have pY := py.trans_le hy
  have pZ := pz.trans_le hz
  unfold sides
  apply sub_le_sub_left
  rw [← div_mul_div_comm, ← div_mul_div_comm]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul hy hx px.le pY.le]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul hz hx px.le pZ.le]


/-- A point still requiring the transfer estimate at some positive scale. -/
def underLine (x y : ℝ) : Prop :=
  10000*y ≤ 1466 ∧ ∃ z : ℝ, 0 < z ∧ ¬ 0 ≤ poly newDims 0 (x*z) (y*z) z

theorem triangle {x y z : ℝ} (hz : 0 < z) (h : central.holds (x/z) (y/z))
    (above : ¬ underLine (x/z) (y/z)) : 0 ≤ poly newDims 0 x y z := by
  by_contra hn
  apply above
  refine ⟨?_,z,hz,?_⟩
  · norm_num [central,Cell.holds,coord] at h
    obtain ⟨_,_,_,ht⟩ := h
    linarith
  · simpa only [div_mul_cancel₀ _ hz.ne'] using hn

def Rect (u v w h : ℚ) : Prop :=
  ∀ x y : ℝ, u ≤ x → x ≤ v → w ≤ y → y ≤ h → underLine x y →
    centralZone (sides x y 1) (sides y 1 x) (sides 1 x y)

theorem rectSplitX {u v w h : ℚ} (m : ℚ) (a : Rect u m w h) (b : Rect m v w h) :
    Rect u v w h := by
  intro x y l r d t
  rcases le_total x (m:ℝ) with h1|h1
  · exact a x y l h1 d t
  · exact b x y h1 r d t

theorem rectSplitY {u v w h : ℚ} (m : ℚ) (a : Rect u v w m) (b : Rect u v m h) :
    Rect u v w h := by
  intro x y l r d t
  rcases le_total y (m:ℝ) with h1|h1
  · exact a x y l r d h1
  · exact b x y l r h1 t

theorem rectLeaf {u v w h : ℚ} (a c ρ : ℚ) (e : Valid u v w h a c ρ) : Rect u v w h := by
  intro x y l r d t _
  obtain ⟨pu,pw,pr,corner,dl,dm,ha,hc,ba,bc,room,ia,ic⟩ := validCast e
  have px := pu.trans_le l
  have py := pw.trans_le d
  have sl := sideMono pu py zero_lt_one l t (le_refl 1)
  have rl := sideMono zero_lt_one px py (le_refl 1) r t
  have tu := sideMono py zero_lt_one pu t (le_refl 1) l
  have tl := sideMono pw zero_lt_one px d (le_refl 1) r
  have ru := sideMono zero_lt_one pu pw (le_refl 1) l d
  unfold sides at *
  simp only [one_mul,mul_one] at *
  refine ⟨a,c,ρ,pr,corner,?_,?_,?_⟩
  · linarith only [room,mul_nonneg (sub_nonneg.mpr dl) (sub_nonneg.mpr tl),
      mul_nonneg (sub_nonneg.mpr dm) (sub_nonneg.mpr ru)]
  · have p : 0 ≤ (dims.b:ℝ)+dims.a*(a:ℝ) := by positivity
    linarith only [ia,mul_le_mul_of_nonneg_left sl p,mul_le_mul_of_nonneg_left tu p,
      mul_le_mul_of_nonneg_left rl (sub_nonneg.mpr ba)]
  · have p : 0 ≤ (dims.b:ℝ)+dims.c*(c:ℝ) := by positivity
    linarith only [ic,mul_le_mul_of_nonneg_left rl p,mul_le_mul_of_nonneg_left tu p,
      mul_le_mul_of_nonneg_left sl (sub_nonneg.mpr bc)]


private theorem wedge14 : cone newDims 0 ⟨1022000000000,146236063339,1000000000000⟩ ⟨5135,733,5000⟩ ⟨9132,1466,10000⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem sector14 {x y z : ℝ} (hz : 0 < z) (ht : 10000*y ≤ 1466*z)
    (hx : 5000*x ≤ 5135*z)
    (hp : 0 ≤ (3639366610000*x + 1088000000000000*y + (-162824269588252)*z)) (he : 0 ≤ ((-1819683305000)*x + 25000000000000*y + (-1796185245765)*z)) :
    0 ≤ poly newDims 0 x y z := by
  by_cases hs : 0 ≤ ((-5690000)*y + 834154*z)
  · have H := wedge14 (((-5690000)*y + 834154*z)/2070799601090000) ((3639366610000*x + 1088000000000000*y + (-162824269588252)*z)/2070799601090000) (((-1819683305000)*x + 25000000000000*y + (-1796185245765)*z)/2070799601090000)
      (div_nonneg hs (by norm_num)) (div_nonneg hp (by norm_num)) (div_nonneg he (by norm_num))
    norm_num at H
    ring_nf at H ⊢
    exact H
  · exfalso
    linarith only [ht,hs]

theorem above14 {u v w h : ℚ} (e : (511/500) ≤ u ∧ v ≤ (1027/1000) ∧ 363936661000*v + 359237049153 ≤ 5000000000000*w) : Rect u v w h := by
  intro x y l r d _ below
  obtain ⟨ht,z,hz,hn⟩ := below
  have liftRat : ∀ a b : ℚ, a ≤ b → (a : ℝ) ≤ (b : ℝ) := by
    intro a b hab
    exact_mod_cast hab
  have e₁ := liftRat _ _ e.1
  have e₂ := liftRat _ _ e.2.1
  have e₃ := liftRat _ _ e.2.2
  push_cast at e₁ e₂ e₃
  exfalso
  apply hn
  have a := mul_le_mul_of_nonneg_right (e₁.trans l) hz.le
  have b := mul_le_mul_of_nonneg_right (r.trans e₂) hz.le
  have c := mul_le_mul_of_nonneg_right ht hz.le
  have f := mul_le_mul_of_nonneg_right e₃ hz.le
  have g := mul_le_mul_of_nonneg_right r hz.le
  have k := mul_le_mul_of_nonneg_right d hz.le
  apply sector14 hz
  · linarith only [c]
  · linarith only [b]
  · linarith only [a,f,g,k,hz]
  · linarith only [f,g,k]

private theorem wedge13 : cone newDims 0 ⟨1015000000000,145951997213,1000000000000⟩ ⟨1022000000000,146236063339,1000000000000⟩ ⟨9132,1466,10000⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem sector13 {x y z : ℝ} (hz : 0 < z) (ht : 10000*y ≤ 1466*z)
    (hx : 1000000000000*x ≤ 1022000000000*z)
    (hp : 0 ≤ (6480027870000*x + 1018000000000000*y + (-155156361450884)*z)) (he : 0 ≤ ((-284066126000000000000)*x + 7000000000000000000000*y + (-733336862601000000000)*z)) :
    0 ≤ poly newDims 0 x y z := by
  by_cases hs : 0 ≤ ((-3639366610000)*x + (-1088000000000000)*y + 162824269588252*z)
  · have H := wedge13 (((-3639366610000)*x + (-1088000000000000)*y + 162824269588252*z)/334539511358000000000000) ((6480027870000*x + 1018000000000000*y + (-155156361450884)*z)/334539511358000000000000) (((-284066126000000000000)*x + 7000000000000000000000*y + (-733336862601000000000)*z)/334539511358000000000000)
      (div_nonneg hs (by norm_num)) (div_nonneg hp (by norm_num)) (div_nonneg he (by norm_num))
    norm_num at H
    ring_nf at H ⊢
    exact H
  · apply sector14 hz ht
    · linarith only [hx,hz]
    · linarith only [hs]
    · linarith only [hs,hx,hz]

theorem above13 {u v w h : ℚ} (e : (203/200) ≤ u ∧ v ≤ (511/500) ∧ 284066126000*v + 733336862601 ≤ 7000000000000*w) : Rect u v w h := by
  intro x y l r d _ below
  obtain ⟨ht,z,hz,hn⟩ := below
  have liftRat : ∀ a b : ℚ, a ≤ b → (a : ℝ) ≤ (b : ℝ) := by
    intro a b hab
    exact_mod_cast hab
  have e₁ := liftRat _ _ e.1
  have e₂ := liftRat _ _ e.2.1
  have e₃ := liftRat _ _ e.2.2
  push_cast at e₁ e₂ e₃
  exfalso
  apply hn
  have a := mul_le_mul_of_nonneg_right (e₁.trans l) hz.le
  have b := mul_le_mul_of_nonneg_right (r.trans e₂) hz.le
  have c := mul_le_mul_of_nonneg_right ht hz.le
  have f := mul_le_mul_of_nonneg_right e₃ hz.le
  have g := mul_le_mul_of_nonneg_right r hz.le
  have k := mul_le_mul_of_nonneg_right d hz.le
  apply sector13 hz
  · linarith only [c]
  · linarith only [b]
  · linarith only [a,f,g,k,hz]
  · linarith only [f,g,k]

private theorem wedge12 : cone newDims 0 ⟨251275000000,36310231257,250000000000⟩ ⟨1015000000000,145951997213,1000000000000⟩ ⟨9132,1466,10000⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem sector12 {x y z : ℝ} (hz : 0 < z) (ht : 10000*y ≤ 1466*z)
    (hx : 1000000000000*x ≤ 1015000000000*z)
    (hp : 0 ≤ (3397687430000*x + 229750000000000*y + (-36784118161076)*z)) (he : 0 ≤ ((-177768046250000000000)*x + 2475000000000000000000*y + (-180796626158425000000)*z)) :
    0 ≤ poly newDims 0 x y z := by
  by_cases hs : 0 ≤ ((-6480027870000)*x + (-1018000000000000)*y + 155156361450884*z)
  · have H := wedge12 (((-6480027870000)*x + (-1018000000000000)*y + 155156361450884*z)/197005940060750000000000) ((3397687430000*x + 229750000000000*y + (-36784118161076)*z)/197005940060750000000000) (((-177768046250000000000)*x + 2475000000000000000000*y + (-180796626158425000000)*z)/197005940060750000000000)
      (div_nonneg hs (by norm_num)) (div_nonneg hp (by norm_num)) (div_nonneg he (by norm_num))
    norm_num at H
    ring_nf at H ⊢
    exact H
  · apply sector13 hz ht
    · linarith only [hx,hz]
    · linarith only [hs]
    · linarith only [hs,hx,hz]

theorem above12 {u v w h : ℚ} (e : (10051/10000) ≤ u ∧ v ≤ (203/200) ∧ 7110721850000*v + 7231865046337 ≤ 99000000000000*w) : Rect u v w h := by
  intro x y l r d _ below
  obtain ⟨ht,z,hz,hn⟩ := below
  have liftRat : ∀ a b : ℚ, a ≤ b → (a : ℝ) ≤ (b : ℝ) := by
    intro a b hab
    exact_mod_cast hab
  have e₁ := liftRat _ _ e.1
  have e₂ := liftRat _ _ e.2.1
  have e₃ := liftRat _ _ e.2.2
  push_cast at e₁ e₂ e₃
  exfalso
  apply hn
  have a := mul_le_mul_of_nonneg_right (e₁.trans l) hz.le
  have b := mul_le_mul_of_nonneg_right (r.trans e₂) hz.le
  have c := mul_le_mul_of_nonneg_right ht hz.le
  have f := mul_le_mul_of_nonneg_right e₃ hz.le
  have g := mul_le_mul_of_nonneg_right r hz.le
  have k := mul_le_mul_of_nonneg_right d hz.le
  apply sector12 hz
  · linarith only [c]
  · linarith only [b]
  · linarith only [a,f,g,k,hz]
  · linarith only [f,g,k]

private theorem wedge11 : cone newDims 0 ⟨250075000000,36207771091,250000000000⟩ ⟨251275000000,36310231257,250000000000⟩ ⟨9132,1466,10000⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem sector11 {x y z : ℝ} (hz : 0 < z) (ht : 10000*y ≤ 1466*z)
    (hx : 250000000000*x ≤ 251275000000*z)
    (hp : 0 ≤ (4422289090000*x + 217750000000000*y + (-35960584396988)*z)) (he : 0 ≤ ((-25615041500000000000)*x + 300000000000000000000*y + (-17826599296750000000)*z)) :
    0 ≤ poly newDims 0 x y z := by
  by_cases hs : 0 ≤ ((-3397687430000)*x + (-229750000000000)*y + 36784118161076*z)
  · have H := wedge11 (((-3397687430000)*x + (-229750000000000)*y + 36784118161076*z)/27617448054500000000000) ((4422289090000*x + 217750000000000*y + (-35960584396988)*z)/27617448054500000000000) (((-25615041500000000000)*x + 300000000000000000000*y + (-17826599296750000000)*z)/27617448054500000000000)
      (div_nonneg hs (by norm_num)) (div_nonneg hp (by norm_num)) (div_nonneg he (by norm_num))
    norm_num at H
    ring_nf at H ⊢
    exact H
  · apply sector12 hz ht
    · linarith only [hx,hz]
    · linarith only [hs]
    · linarith only [hs,hx,hz]

theorem above11 {u v w h : ℚ} (e : (10003/10000) ≤ u ∧ v ≤ (10051/10000) ∧ 102460166000*v + 71306397187 ≤ 1200000000000*w) : Rect u v w h := by
  intro x y l r d _ below
  obtain ⟨ht,z,hz,hn⟩ := below
  have liftRat : ∀ a b : ℚ, a ≤ b → (a : ℝ) ≤ (b : ℝ) := by
    intro a b hab
    exact_mod_cast hab
  have e₁ := liftRat _ _ e.1
  have e₂ := liftRat _ _ e.2.1
  have e₃ := liftRat _ _ e.2.2
  push_cast at e₁ e₂ e₃
  exfalso
  apply hn
  have a := mul_le_mul_of_nonneg_right (e₁.trans l) hz.le
  have b := mul_le_mul_of_nonneg_right (r.trans e₂) hz.le
  have c := mul_le_mul_of_nonneg_right ht hz.le
  have f := mul_le_mul_of_nonneg_right e₃ hz.le
  have g := mul_le_mul_of_nonneg_right r hz.le
  have k := mul_le_mul_of_nonneg_right d hz.le
  apply sector11 hz
  · linarith only [c]
  · linarith only [b]
  · linarith only [a,f,g,k,hz]
  · linarith only [f,g,k]

private theorem wedge10 : cone newDims 0 ⟨998520000000,144668217467,1000000000000⟩ ⟨250075000000,36207771091,250000000000⟩ ⟨9132,1466,10000⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem sector10 {x y z : ℝ} (hz : 0 < z) (ht : 10000*y ≤ 1466*z)
    (hx : 250000000000*x ≤ 250075000000*z)
    (hp : 0 ≤ (19317825330000*x + 853200000000000*y + (-142720158091356)*z)) (he : 0 ≤ ((-40716724250000000000)*x + 445000000000000000000*y + (-23720893274705000000)*z)) :
    0 ≤ poly newDims 0 x y z := by
  by_cases hs : 0 ≤ ((-4422289090000)*x + (-217750000000000)*y + 35960584396988*z)
  · have H := wedge10 (((-4422289090000)*x + (-217750000000000)*y + 35960584396988*z)/43335941401950000000000) ((19317825330000*x + 853200000000000*y + (-142720158091356)*z)/43335941401950000000000) (((-40716724250000000000)*x + 445000000000000000000*y + (-23720893274705000000)*z)/43335941401950000000000)
      (div_nonneg hs (by norm_num)) (div_nonneg hp (by norm_num)) (div_nonneg he (by norm_num))
    norm_num at H
    ring_nf at H ⊢
    exact H
  · apply sector11 hz ht
    · linarith only [hx,hz]
    · linarith only [hs]
    · linarith only [hs,hx,hz]

theorem above10 {u v w h : ℚ} (e : (24963/25000) ≤ u ∧ v ≤ (10003/10000) ∧ 8143344850000*v + 4744178654941 ≤ 89000000000000*w) : Rect u v w h := by
  intro x y l r d _ below
  obtain ⟨ht,z,hz,hn⟩ := below
  have liftRat : ∀ a b : ℚ, a ≤ b → (a : ℝ) ≤ (b : ℝ) := by
    intro a b hab
    exact_mod_cast hab
  have e₁ := liftRat _ _ e.1
  have e₂ := liftRat _ _ e.2.1
  have e₃ := liftRat _ _ e.2.2
  push_cast at e₁ e₂ e₃
  exfalso
  apply hn
  have a := mul_le_mul_of_nonneg_right (e₁.trans l) hz.le
  have b := mul_le_mul_of_nonneg_right (r.trans e₂) hz.le
  have c := mul_le_mul_of_nonneg_right ht hz.le
  have f := mul_le_mul_of_nonneg_right e₃ hz.le
  have g := mul_le_mul_of_nonneg_right r hz.le
  have k := mul_le_mul_of_nonneg_right d hz.le
  apply sector10 hz
  · linarith only [c]
  · linarith only [b]
  · linarith only [a,f,g,k,hz]
  · linarith only [f,g,k]

private theorem wedge9 : cone newDims 0 ⟨997870000000,144607265223,1000000000000⟩ ⟨998520000000,144668217467,1000000000000⟩ ⟨9132,1466,10000⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem sector9 {x y z : ℝ} (hz : 0 < z) (ht : 10000*y ≤ 1466*z)
    (hx : 1000000000000*x ≤ 998520000000*z)
    (hp : 0 ≤ (19927347770000*x + 846700000000000*y + (-142323873983564)*z)) (he : 0 ≤ ((-60952244000000000000)*x + 650000000000000000000*y + (-33172306674670000000)*z)) :
    0 ≤ poly newDims 0 x y z := by
  by_cases hs : 0 ≤ ((-19317825330000)*x + (-853200000000000)*y + 142720158091356*z)
  · have H := wedge9 (((-19317825330000)*x + (-853200000000000)*y + 142720158091356*z)/64561041045300000000000) ((19927347770000*x + 846700000000000*y + (-142323873983564)*z)/64561041045300000000000) (((-60952244000000000000)*x + 650000000000000000000*y + (-33172306674670000000)*z)/64561041045300000000000)
      (div_nonneg hs (by norm_num)) (div_nonneg hp (by norm_num)) (div_nonneg he (by norm_num))
    norm_num at H
    ring_nf at H ⊢
    exact H
  · apply sector10 hz ht
    · linarith only [hx,hz]
    · linarith only [hs]
    · linarith only [hs,hx,hz]

theorem above9 {u v w h : ℚ} (e : (99787/100000) ≤ u ∧ v ≤ (24963/25000) ∧ 6095224400000*v + 3317230667467 ≤ 65000000000000*w) : Rect u v w h := by
  intro x y l r d _ below
  obtain ⟨ht,z,hz,hn⟩ := below
  have liftRat : ∀ a b : ℚ, a ≤ b → (a : ℝ) ≤ (b : ℝ) := by
    intro a b hab
    exact_mod_cast hab
  have e₁ := liftRat _ _ e.1
  have e₂ := liftRat _ _ e.2.1
  have e₃ := liftRat _ _ e.2.2
  push_cast at e₁ e₂ e₃
  exfalso
  apply hn
  have a := mul_le_mul_of_nonneg_right (e₁.trans l) hz.le
  have b := mul_le_mul_of_nonneg_right (r.trans e₂) hz.le
  have c := mul_le_mul_of_nonneg_right ht hz.le
  have f := mul_le_mul_of_nonneg_right e₃ hz.le
  have g := mul_le_mul_of_nonneg_right r hz.le
  have k := mul_le_mul_of_nonneg_right d hz.le
  apply sector9 hz
  · linarith only [c]
  · linarith only [b]
  · linarith only [a,f,g,k,hz]
  · linarith only [f,g,k]

private theorem wedge8 : cone newDims 0 ⟨997620000000,144583610763,1000000000000⟩ ⟨997870000000,144607265223,1000000000000⟩ ⟨9132,1466,10000⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem sector8 {x y z : ℝ} (hz : 0 < z) (ht : 10000*y ≤ 1466*z)
    (hx : 1000000000000*x ≤ 997870000000*z)
    (hp : 0 ≤ (20163892370000*x + 844200000000000*y + (-142173386512284)*z)) (he : 0 ≤ ((-23654460000000000000)*x + 250000000000000000000*y + (-12547740305550000000)*z)) :
    0 ≤ poly newDims 0 x y z := by
  by_cases hs : 0 ≤ ((-19927347770000)*x + (-846700000000000)*y + 142323873983564*z)
  · have H := wedge8 (((-19927347770000)*x + (-846700000000000)*y + 142323873983564*z)/25010068224500000000000) ((20163892370000*x + 844200000000000*y + (-142173386512284)*z)/25010068224500000000000) (((-23654460000000000000)*x + 250000000000000000000*y + (-12547740305550000000)*z)/25010068224500000000000)
      (div_nonneg hs (by norm_num)) (div_nonneg hp (by norm_num)) (div_nonneg he (by norm_num))
    norm_num at H
    ring_nf at H ⊢
    exact H
  · apply sector9 hz ht
    · linarith only [hx,hz]
    · linarith only [hs]
    · linarith only [hs,hx,hz]

theorem above8 {u v w h : ℚ} (e : (49881/50000) ≤ u ∧ v ≤ (99787/100000) ∧ 473089200000*v + 250954806111 ≤ 5000000000000*w) : Rect u v w h := by
  intro x y l r d _ below
  obtain ⟨ht,z,hz,hn⟩ := below
  have liftRat : ∀ a b : ℚ, a ≤ b → (a : ℝ) ≤ (b : ℝ) := by
    intro a b hab
    exact_mod_cast hab
  have e₁ := liftRat _ _ e.1
  have e₂ := liftRat _ _ e.2.1
  have e₃ := liftRat _ _ e.2.2
  push_cast at e₁ e₂ e₃
  exfalso
  apply hn
  have a := mul_le_mul_of_nonneg_right (e₁.trans l) hz.le
  have b := mul_le_mul_of_nonneg_right (r.trans e₂) hz.le
  have c := mul_le_mul_of_nonneg_right ht hz.le
  have f := mul_le_mul_of_nonneg_right e₃ hz.le
  have g := mul_le_mul_of_nonneg_right r hz.le
  have k := mul_le_mul_of_nonneg_right d hz.le
  apply sector8 hz
  · linarith only [c]
  · linarith only [b]
  · linarith only [a,f,g,k,hz]
  · linarith only [f,g,k]

private theorem wedge7 : cone newDims 0 ⟨997500000000,144572214871,1000000000000⟩ ⟨997620000000,144583610763,1000000000000⟩ ⟨9132,1466,10000⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem sector7 {x y z : ℝ} (hz : 0 < z) (ht : 10000*y ≤ 1466*z)
    (hx : 1000000000000*x ≤ 997620000000*z)
    (hp : 0 ≤ (20277851290000*x + 843000000000000*y + (-142101533798028)*z)) (he : 0 ≤ ((-11395892000000000000)*x + 120000000000000000000*y + (-5981263514520000000)*z)) :
    0 ≤ poly newDims 0 x y z := by
  by_cases hs : 0 ≤ ((-20163892370000)*x + (-844200000000000)*y + 142173386512284*z)
  · have H := wedge7 (((-20163892370000)*x + (-844200000000000)*y + 142173386512284*z)/12040079110800000000000) ((20277851290000*x + 843000000000000*y + (-142101533798028)*z)/12040079110800000000000) (((-11395892000000000000)*x + 120000000000000000000*y + (-5981263514520000000)*z)/12040079110800000000000)
      (div_nonneg hs (by norm_num)) (div_nonneg hp (by norm_num)) (div_nonneg he (by norm_num))
    norm_num at H
    ring_nf at H ⊢
    exact H
  · apply sector8 hz ht
    · linarith only [hx,hz]
    · linarith only [hs]
    · linarith only [hs,hx,hz]

theorem above7 {u v w h : ℚ} (e : (399/400) ≤ u ∧ v ≤ (49881/50000) ∧ 284897300000*v + 149531587863 ≤ 3000000000000*w) : Rect u v w h := by
  intro x y l r d _ below
  obtain ⟨ht,z,hz,hn⟩ := below
  have liftRat : ∀ a b : ℚ, a ≤ b → (a : ℝ) ≤ (b : ℝ) := by
    intro a b hab
    exact_mod_cast hab
  have e₁ := liftRat _ _ e.1
  have e₂ := liftRat _ _ e.2.1
  have e₃ := liftRat _ _ e.2.2
  push_cast at e₁ e₂ e₃
  exfalso
  apply hn
  have a := mul_le_mul_of_nonneg_right (e₁.trans l) hz.le
  have b := mul_le_mul_of_nonneg_right (r.trans e₂) hz.le
  have c := mul_le_mul_of_nonneg_right ht hz.le
  have f := mul_le_mul_of_nonneg_right e₃ hz.le
  have g := mul_le_mul_of_nonneg_right r hz.le
  have k := mul_le_mul_of_nonneg_right d hz.le
  apply sector7 hz
  · linarith only [c]
  · linarith only [b]
  · linarith only [a,f,g,k,hz]
  · linarith only [f,g,k]

private theorem wedge6 : cone newDims 0 ⟨997250000000,144548386377,1000000000000⟩ ⟨997500000000,144572214871,1000000000000⟩ ⟨9132,1466,10000⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem sector6 {x y z : ℝ} (hz : 0 < z) (ht : 10000*y ≤ 1466*z)
    (hx : 1000000000000*x ≤ 997500000000*z)
    (hp : 0 ≤ (20516136230000*x + 840500000000000*y + (-141952635605236)*z)) (he : 0 ≤ ((-23828494000000000000)*x + 250000000000000000000*y + (-12374130952750000000)*z)) :
    0 ≤ poly newDims 0 x y z := by
  by_cases hs : 0 ≤ ((-20277851290000)*x + (-843000000000000)*y + 142101533798028*z)
  · have H := wedge6 (((-20277851290000)*x + (-843000000000000)*y + 142101533798028*z)/25156883264500000000000) ((20516136230000*x + 840500000000000*y + (-141952635605236)*z)/25156883264500000000000) (((-23828494000000000000)*x + 250000000000000000000*y + (-12374130952750000000)*z)/25156883264500000000000)
      (div_nonneg hs (by norm_num)) (div_nonneg hp (by norm_num)) (div_nonneg he (by norm_num))
    norm_num at H
    ring_nf at H ⊢
    exact H
  · apply sector7 hz ht
    · linarith only [hx,hz]
    · linarith only [hs]
    · linarith only [hs,hx,hz]

theorem above6 {u v w h : ℚ} (e : (3989/4000) ≤ u ∧ v ≤ (399/400) ∧ 95313976000*v + 49496523811 ≤ 1000000000000*w) : Rect u v w h := by
  intro x y l r d _ below
  obtain ⟨ht,z,hz,hn⟩ := below
  have liftRat : ∀ a b : ℚ, a ≤ b → (a : ℝ) ≤ (b : ℝ) := by
    intro a b hab
    exact_mod_cast hab
  have e₁ := liftRat _ _ e.1
  have e₂ := liftRat _ _ e.2.1
  have e₃ := liftRat _ _ e.2.2
  push_cast at e₁ e₂ e₃
  exfalso
  apply hn
  have a := mul_le_mul_of_nonneg_right (e₁.trans l) hz.le
  have b := mul_le_mul_of_nonneg_right (r.trans e₂) hz.le
  have c := mul_le_mul_of_nonneg_right ht hz.le
  have f := mul_le_mul_of_nonneg_right e₃ hz.le
  have g := mul_le_mul_of_nonneg_right r hz.le
  have k := mul_le_mul_of_nonneg_right d hz.le
  apply sector6 hz
  · linarith only [c]
  · linarith only [b]
  · linarith only [a,f,g,k,hz]
  · linarith only [f,g,k]

private theorem wedge5 : cone newDims 0 ⟨996600000000,144485880947,1000000000000⟩ ⟨997250000000,144548386377,1000000000000⟩ ⟨9132,1466,10000⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem sector5 {x y z : ℝ} (hz : 0 < z) (ht : 10000*y ≤ 1466*z)
    (hx : 1000000000000*x ≤ 997250000000*z)
    (hp : 0 ≤ (21141190530000*x + 834000000000000*y + (-141570535191996)*z)) (he : 0 ≤ ((-62505430000000000000)*x + 650000000000000000000*y + (-31622911077550000000)*z)) :
    0 ≤ poly newDims 0 x y z := by
  by_cases hs : 0 ≤ ((-20516136230000)*x + (-840500000000000)*y + 141952635605236*z)
  · have H := wedge5 (((-20516136230000)*x + (-840500000000000)*y + 141952635605236*z)/65871302464500000000000) ((21141190530000*x + 834000000000000*y + (-141570535191996)*z)/65871302464500000000000) (((-62505430000000000000)*x + 650000000000000000000*y + (-31622911077550000000)*z)/65871302464500000000000)
      (div_nonneg hs (by norm_num)) (div_nonneg hp (by norm_num)) (div_nonneg he (by norm_num))
    norm_num at H
    ring_nf at H ⊢
    exact H
  · apply sector6 hz ht
    · linarith only [hx,hz]
    · linarith only [hs]
    · linarith only [hs,hx,hz]

theorem above5 {u v w h : ℚ} (e : (4983/5000) ≤ u ∧ v ≤ (3989/4000) ∧ 96162200000*v + 48650632427 ≤ 1000000000000*w) : Rect u v w h := by
  intro x y l r d _ below
  obtain ⟨ht,z,hz,hn⟩ := below
  have liftRat : ∀ a b : ℚ, a ≤ b → (a : ℝ) ≤ (b : ℝ) := by
    intro a b hab
    exact_mod_cast hab
  have e₁ := liftRat _ _ e.1
  have e₂ := liftRat _ _ e.2.1
  have e₃ := liftRat _ _ e.2.2
  push_cast at e₁ e₂ e₃
  exfalso
  apply hn
  have a := mul_le_mul_of_nonneg_right (e₁.trans l) hz.le
  have b := mul_le_mul_of_nonneg_right (r.trans e₂) hz.le
  have c := mul_le_mul_of_nonneg_right ht hz.le
  have f := mul_le_mul_of_nonneg_right e₃ hz.le
  have g := mul_le_mul_of_nonneg_right r hz.le
  have k := mul_le_mul_of_nonneg_right d hz.le
  apply sector5 hz
  · linarith only [c]
  · linarith only [b]
  · linarith only [a,f,g,k,hz]
  · linarith only [f,g,k]

private theorem wedge4 : cone newDims 0 ⟨99480000000,14430861589,100000000000⟩ ⟨996600000000,144485880947,1000000000000⟩ ⟨9132,1466,10000⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem sector4 {x y z : ℝ} (hz : 0 < z) (ht : 10000*y ≤ 1466*z)
    (hx : 1000000000000*x ≤ 996600000000*z)
    (hp : 0 ≤ (2291384110000*x + 81600000000000*y + (-14055051969252)*z)) (he : 0 ≤ ((-17726505700000000000)*x + 180000000000000000000*y + (-8341222989840000000)*z)) :
    0 ≤ poly newDims 0 x y z := by
  by_cases hs : 0 ≤ ((-21141190530000)*x + (-834000000000000)*y + 141570535191996*z)
  · have H := wedge4 (((-21141190530000)*x + (-834000000000000)*y + 141570535191996*z)/18589320049200000000000) ((2291384110000*x + 81600000000000*y + (-14055051969252)*z)/18589320049200000000000) (((-17726505700000000000)*x + 180000000000000000000*y + (-8341222989840000000)*z)/18589320049200000000000)
      (div_nonneg hs (by norm_num)) (div_nonneg hp (by norm_num)) (div_nonneg he (by norm_num))
    norm_num at H
    ring_nf at H ⊢
    exact H
  · apply sector5 hz ht
    · linarith only [hx,hz]
    · linarith only [hs]
    · linarith only [hs,hx,hz]

theorem above4 {u v w h : ℚ} (e : (2487/2500) ≤ u ∧ v ≤ (4983/5000) ∧ 221581321250*v + 104265287373 ≤ 2250000000000*w) : Rect u v w h := by
  intro x y l r d _ below
  obtain ⟨ht,z,hz,hn⟩ := below
  have liftRat : ∀ a b : ℚ, a ≤ b → (a : ℝ) ≤ (b : ℝ) := by
    intro a b hab
    exact_mod_cast hab
  have e₁ := liftRat _ _ e.1
  have e₂ := liftRat _ _ e.2.1
  have e₃ := liftRat _ _ e.2.2
  push_cast at e₁ e₂ e₃
  exfalso
  apply hn
  have a := mul_le_mul_of_nonneg_right (e₁.trans l) hz.le
  have b := mul_le_mul_of_nonneg_right (r.trans e₂) hz.le
  have c := mul_le_mul_of_nonneg_right ht hz.le
  have f := mul_le_mul_of_nonneg_right e₃ hz.le
  have g := mul_le_mul_of_nonneg_right r hz.le
  have k := mul_le_mul_of_nonneg_right d hz.le
  apply sector4 hz
  · linarith only [c]
  · linarith only [b]
  · linarith only [a,f,g,k,hz]
  · linarith only [f,g,k]

private theorem wedge3 : cone newDims 0 ⟨495000000000,71902774137,500000000000⟩ ⟨99480000000,14430861589,100000000000⟩ ⟨9132,1466,10000⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem sector3 {x y z : ℝ} (hz : 0 < z) (ht : 10000*y ≤ 1466*z)
    (hx : 100000000000*x ≤ 99480000000*z)
    (hp : 0 ≤ (13972258630000*x + 384000000000000*y + (-69053866580916)*z)) (he : 0 ≤ ((-25153380800000000000)*x + 240000000000000000000*y + (-9611484593760000000)*z)) :
    0 ≤ poly newDims 0 x y z := by
  by_cases hs : 0 ≤ ((-2291384110000)*x + (-81600000000000)*y + 14055051969252*z)
  · have H := wedge3 (((-2291384110000)*x + (-81600000000000)*y + 14055051969252*z)/26024480596800000000000) ((13972258630000*x + 384000000000000*y + (-69053866580916)*z)/26024480596800000000000) (((-25153380800000000000)*x + 240000000000000000000*y + (-9611484593760000000)*z)/26024480596800000000000)
      (div_nonneg hs (by norm_num)) (div_nonneg hp (by norm_num)) (div_nonneg he (by norm_num))
    norm_num at H
    ring_nf at H ⊢
    exact H
  · apply sector4 hz ht
    · linarith only [hx,hz]
    · linarith only [hs]
    · linarith only [hs,hx,hz]

theorem above3 {u v w h : ℚ} (e : (99/100) ≤ u ∧ v ≤ (2487/2500) ∧ 157208630000*v + 60071778711 ≤ 1500000000000*w) : Rect u v w h := by
  intro x y l r d _ below
  obtain ⟨ht,z,hz,hn⟩ := below
  have liftRat : ∀ a b : ℚ, a ≤ b → (a : ℝ) ≤ (b : ℝ) := by
    intro a b hab
    exact_mod_cast hab
  have e₁ := liftRat _ _ e.1
  have e₂ := liftRat _ _ e.2.1
  have e₃ := liftRat _ _ e.2.2
  push_cast at e₁ e₂ e₃
  exfalso
  apply hn
  have a := mul_le_mul_of_nonneg_right (e₁.trans l) hz.le
  have b := mul_le_mul_of_nonneg_right (r.trans e₂) hz.le
  have c := mul_le_mul_of_nonneg_right ht hz.le
  have f := mul_le_mul_of_nonneg_right e₃ hz.le
  have g := mul_le_mul_of_nonneg_right r hz.le
  have k := mul_le_mul_of_nonneg_right d hz.le
  apply sector3 hz
  · linarith only [c]
  · linarith only [b]
  · linarith only [a,f,g,k,hz]
  · linarith only [f,g,k]

private theorem wedge2 : cone newDims 0 ⟨977000000000,142210154841,1000000000000⟩ ⟨495000000000,71902774137,500000000000⟩ ⟨9132,1466,10000⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem sector2 {x y z : ℝ} (hz : 0 < z) (ht : 10000*y ≤ 1466*z)
    (hx : 500000000000*x ≤ 495000000000*z)
    (hp : 0 ≤ (43898451590000*x + 638000000000000*y + (-133618865991988)*z)) (he : 0 ≤ ((-797696716500000000000)*x + 6500000000000000000000*y + (-145016314446000000000)*z)) :
    0 ≤ poly newDims 0 x y z := by
  by_cases hs : 0 ≤ ((-13972258630000)*x + (-384000000000000)*y + 69053866580916*z)
  · have H := wedge2 (((-13972258630000)*x + (-384000000000000)*y + 69053866580916*z)/794270440462000000000000) ((43898451590000*x + 638000000000000*y + (-133618865991988)*z)/794270440462000000000000) (((-797696716500000000000)*x + 6500000000000000000000*y + (-145016314446000000000)*z)/794270440462000000000000)
      (div_nonneg hs (by norm_num)) (div_nonneg hp (by norm_num)) (div_nonneg he (by norm_num))
    norm_num at H
    ring_nf at H ⊢
    exact H
  · apply sector3 hz ht
    · linarith only [hx,hz]
    · linarith only [hs]
    · linarith only [hs,hx,hz]

theorem above2 {u v w h : ℚ} (e : (977/1000) ≤ u ∧ v ≤ (99/100) ∧ 398848358250*v + 72508157223 ≤ 3250000000000*w) : Rect u v w h := by
  intro x y l r d _ below
  obtain ⟨ht,z,hz,hn⟩ := below
  have liftRat : ∀ a b : ℚ, a ≤ b → (a : ℝ) ≤ (b : ℝ) := by
    intro a b hab
    exact_mod_cast hab
  have e₁ := liftRat _ _ e.1
  have e₂ := liftRat _ _ e.2.1
  have e₃ := liftRat _ _ e.2.2
  push_cast at e₁ e₂ e₃
  exfalso
  apply hn
  have a := mul_le_mul_of_nonneg_right (e₁.trans l) hz.le
  have b := mul_le_mul_of_nonneg_right (r.trans e₂) hz.le
  have c := mul_le_mul_of_nonneg_right ht hz.le
  have f := mul_le_mul_of_nonneg_right e₃ hz.le
  have g := mul_le_mul_of_nonneg_right r hz.le
  have k := mul_le_mul_of_nonneg_right d hz.le
  apply sector2 hz
  · linarith only [c]
  · linarith only [b]
  · linarith only [a,f,g,k,hz]
  · linarith only [f,g,k]

private theorem wedge1 : cone newDims 0 ⟨118875000000,17219130527,125000000000⟩ ⟨977000000000,142210154841,1000000000000⟩ ⟨9132,1466,10000⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem sector1 {x y z : ℝ} (hz : 0 < z) (ht : 10000*y ≤ 1466*z)
    (hx : 1000000000000*x ≤ 977000000000*z)
    (hp : 0 ≤ (11058694730000*x + 47250000000000*y + (-17025650027436)*z)) (he : 0 ≤ ((-557138828125000000000)*x + 3250000000000000000000*y + 82141631844875000000*z)) :
    0 ≤ poly newDims 0 x y z := by
  by_cases hs : 0 ≤ ((-43898451590000)*x + (-638000000000000)*y + 133618865991988*z)
  · have H := wedge1 (((-43898451590000)*x + (-638000000000000)*y + 133618865991988*z)/498124540011250000000000) ((11058694730000*x + 47250000000000*y + (-17025650027436)*z)/498124540011250000000000) (((-557138828125000000000)*x + 3250000000000000000000*y + 82141631844875000000*z)/498124540011250000000000)
      (div_nonneg hs (by norm_num)) (div_nonneg hp (by norm_num)) (div_nonneg he (by norm_num))
    norm_num at H
    ring_nf at H ⊢
    exact H
  · apply sector2 hz ht
    · linarith only [hx,hz]
    · linarith only [hs]
    · linarith only [hs,hx,hz]

theorem above1 {u v w h : ℚ} (e : (951/1000) ≤ u ∧ v ≤ (977/1000) ∧ 4457110625000*v - 657133054759 ≤ 26000000000000*w) : Rect u v w h := by
  intro x y l r d _ below
  obtain ⟨ht,z,hz,hn⟩ := below
  have liftRat : ∀ a b : ℚ, a ≤ b → (a : ℝ) ≤ (b : ℝ) := by
    intro a b hab
    exact_mod_cast hab
  have e₁ := liftRat _ _ e.1
  have e₂ := liftRat _ _ e.2.1
  have e₃ := liftRat _ _ e.2.2
  push_cast at e₁ e₂ e₃
  exfalso
  apply hn
  have a := mul_le_mul_of_nonneg_right (e₁.trans l) hz.le
  have b := mul_le_mul_of_nonneg_right (r.trans e₂) hz.le
  have c := mul_le_mul_of_nonneg_right ht hz.le
  have f := mul_le_mul_of_nonneg_right e₃ hz.le
  have g := mul_le_mul_of_nonneg_right r hz.le
  have k := mul_le_mul_of_nonneg_right d hz.le
  apply sector1 hz
  · linarith only [c]
  · linarith only [b]
  · linarith only [a,f,g,k,hz]
  · linarith only [f,g,k]

private theorem wedge0 : cone newDims 0 ⟨4566,645,5000⟩ ⟨118875000000,17219130527,125000000000⟩ ⟨9132,1466,10000⟩ :=
  Expand.cone_of (by decide +kernel)

private theorem sector0 {x y z : ℝ} (hz : 0 < z) (ht : 10000*y ≤ 1466*z)
    (hx : 125000000000*x ≤ 118875000000*z)
    (hp : 0 ≤ (880000*x + (-803616)*z)) (he : 0 ≤ ((-5470652635000)*x + 23625000000000*y + 1948174986282*z)) :
    0 ≤ poly newDims 0 x y z := by
  by_cases hs : 0 ≤ ((-11058694730000)*x + (-47250000000000)*y + 17025650027436*z)
  · have H := wedge0 (((-11058694730000)*x + (-47250000000000)*y + 17025650027436*z)/4158000000000000) ((880000*x + (-803616)*z)/4158000000000000) (((-5470652635000)*x + 23625000000000*y + 1948174986282*z)/4158000000000000)
      (div_nonneg hs (by norm_num)) (div_nonneg hp (by norm_num)) (div_nonneg he (by norm_num))
    norm_num at H
    ring_nf at H ⊢
    exact H
  · apply sector1 hz ht
    · linarith only [hx,hz]
    · linarith only [hs]
    · linarith only [hs,hx,hz]

theorem above0 {u v w h : ℚ} (e : (2283/2500) ≤ u ∧ v ≤ (951/1000) ∧ 390760902500*v - 139155356163 ≤ 1687500000000*w) : Rect u v w h := by
  intro x y l r d _ below
  obtain ⟨ht,z,hz,hn⟩ := below
  have liftRat : ∀ a b : ℚ, a ≤ b → (a : ℝ) ≤ (b : ℝ) := by
    intro a b hab
    exact_mod_cast hab
  have e₁ := liftRat _ _ e.1
  have e₂ := liftRat _ _ e.2.1
  have e₃ := liftRat _ _ e.2.2
  push_cast at e₁ e₂ e₃
  exfalso
  apply hn
  have a := mul_le_mul_of_nonneg_right (e₁.trans l) hz.le
  have b := mul_le_mul_of_nonneg_right (r.trans e₂) hz.le
  have c := mul_le_mul_of_nonneg_right ht hz.le
  have f := mul_le_mul_of_nonneg_right e₃ hz.le
  have g := mul_le_mul_of_nonneg_right r hz.le
  have k := mul_le_mul_of_nonneg_right d hz.le
  apply sector0 hz
  · linarith only [c]
  · linarith only [b]
  · linarith only [a,f,g,k,hz]
  · linarith only [f,g,k]

end Boost.Chord.Mirror
