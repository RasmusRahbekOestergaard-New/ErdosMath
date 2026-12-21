import Mathlib
/- Extracted definitions from the 248 ppm project. See LICENSE and NOTICE. -/
namespace Boost.Turn.Four

abbrev Shape (m r : ℕ) := {s : Finset (Fin m) // s.card = r}
end Boost.Turn.Four

noncomputable section
open Finset
namespace Boost.Turn.Tilt

abbrev Pos := ZMod 7
abbrev Frame := Fin 6

def frameMask : Fin 4 → Frame → ℕ :=
  ![![1,1,1,1,1,1],![3,5,9,3,5,9],![11,13,11,13,11,13],![116,114,116,114,116,114]]

def blue (b : Fin 4) (u : Frame) (p : Pos) : Prop := frameMask b u / 2^p.val % 2 = 1

instance (b : Fin 4) (u : Frame) (p : Pos) : Decidable (blue b u p) := by
  unfold blue
  infer_instance

def overlap (b c : Fin 4) (u v : Frame) (h : Pos) :=
  (univ.filter fun p => blue c v p ∧ blue b u (p+h)).card

def entry : Fin 4 → Fin 4 → ℚ :=
  ![![48/42,54/42,60/42,66/42],![54/42,68/42,84/42,102/42],
    ![60/42,84/42,117/42,153/42],![66/42,102/42,153/42,234/42]]

end Boost.Turn.Tilt
noncomputable section
open scoped Classical
open Finset
open Fintype (card)
namespace Boost.Turn.Tilt
open Four (Shape)

abbrev Idx (n : ℕ) := Fin (250156376414658612369391272432266309553605493604229443214727253361473302370553405096101542041449486*n)
abbrev Counts (n : ℕ) := Shape (250156376414658612369391272432266309553605493604229443214727253361473302370553405096101542041449486*n) (21885978650801738288812829241120580574186442663003176897265665256699544844063221534914744309653012*n) × Shape (228270397763856874080578443191145728979419050941226266317461588104773757526490183561186797731796474*n) (119653231986396559634095295536258855101751005953971268329004095645134279759931835512140587780331649*n) ×
  Shape (108617165777460314446483147654886873877668044987254997988457492459639477766558348049046209951464825*n) (64913683553058803636915969920144662990135399861793365917281859474556670337517517986013443054479009*n)

variable {n : ℕ}

private theorem shape_ne {m r : ℕ} (h : r ≤ m) : Nonempty (Shape m r) := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m)))
    (n := r) (by simpa)
  exact ⟨s,hs⟩

instance counts_ne : Nonempty (Counts n) := by
  obtain ⟨a⟩ := shape_ne (show 21885978650801738288812829241120580574186442663003176897265665256699544844063221534914744309653012*n ≤ 250156376414658612369391272432266309553605493604229443214727253361473302370553405096101542041449486*n by omega)
  obtain ⟨b⟩ := shape_ne (show 119653231986396559634095295536258855101751005953971268329004095645134279759931835512140587780331649*n ≤ 228270397763856874080578443191145728979419050941226266317461588104773757526490183561186797731796474*n by omega)
  obtain ⟨c⟩ := shape_ne (show 64913683553058803636915969920144662990135399861793365917281859474556670337517517986013443054479009*n ≤ 108617165777460314446483147654886873877668044987254997988457492459639477766558348049046209951464825*n by omega)
  exact ⟨a,b,c⟩

section
variable {m r l k : ℕ}

private def rest (s : Shape m r) (h : m = r + l) : {i // i ∉ s.val} ≃ Fin l :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, s.property, Fintype.card_fin,
      Fintype.card_fin]; omega)

private def step (h : m = r + l) (s : Shape m r) (g : Fin l → Fin k) (i : Fin m) : Fin (k+1) :=
  if hi : i ∈ s.val then 0 else (g (rest s h ⟨i,hi⟩)).succ

variable (h : m = r + l)

private theorem step_eq {s t : Shape m r} {g j : Fin l → Fin k}
    (he : step h s g = step h t j) : s = t ∧ g = j := by
  have hs : s = t := by
    apply Subtype.ext
    ext i
    have eq := congrFun he i
    unfold step at eq
    split_ifs at eq <;> simp_all
    exact Fin.succ_ne_zero _ eq.symm
  subst t
  refine ⟨rfl, ?_⟩
  funext a
  obtain ⟨i,rfl⟩ := (rest s h).surjective a
  simpa [step,i.property] using congrFun he i.val

@[to_additive]
private theorem step_prod {M : Type} [CommMonoid M] (s : Shape m r) (g : Fin l → Fin k)
    (f : Fin (k+1) → M) : (∏ i, f (step h s g i)) = f 0 ^ r * ∏ i, f (g i).succ := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ s.val)]
  congr 1
  · simp [step, s.property]
  · exact Fintype.prod_equiv (rest s h) _ _ (fun i => by simp [step,i.property])
end

def flag (s : Counts n) : Idx n → Fin 4 :=
  step (show 250156376414658612369391272432266309553605493604229443214727253361473302370553405096101542041449486*n = 21885978650801738288812829241120580574186442663003176897265665256699544844063221534914744309653012*n + 228270397763856874080578443191145728979419050941226266317461588104773757526490183561186797731796474*n by omega) s.1
    (step (show 228270397763856874080578443191145728979419050941226266317461588104773757526490183561186797731796474*n = 119653231986396559634095295536258855101751005953971268329004095645134279759931835512140587780331649*n + 108617165777460314446483147654886873877668044987254997988457492459639477766558348049046209951464825*n by omega) s.2.1
      (step (show 108617165777460314446483147654886873877668044987254997988457492459639477766558348049046209951464825*n = 64913683553058803636915969920144662990135399861793365917281859474556670337517517986013443054479009*n + 43703482224401510809567177734742210887532645125461632071175632985082807429040830063032766896985816*n by omega) s.2.2 (fun _ => (0 : Fin 1))))

theorem flag_inj : Function.Injective (flag (n := n)) := by
  intro s t he
  unfold flag at he
  obtain ⟨ha,he⟩ := step_eq _ he
  obtain ⟨hb,he⟩ := step_eq _ he
  exact Prod.ext ha (Prod.ext hb (step_eq _ he).1)

@[to_additive]
theorem split_prod {M : Type} [CommMonoid M] (s : Counts n) (f : Fin 4 → M) :
    (∏ i, f (flag s i)) = f 0 ^ (21885978650801738288812829241120580574186442663003176897265665256699544844063221534914744309653012*n) * (f 1 ^ (119653231986396559634095295536258855101751005953971268329004095645134279759931835512140587780331649*n) * (f 2 ^ (64913683553058803636915969920144662990135399861793365917281859474556670337517517986013443054479009*n) * f 3 ^ (43703482224401510809567177734742210887532645125461632071175632985082807429040830063032766896985816*n))) := by
  unfold flag
  rw [step_prod, step_prod (f := fun i => f i.succ), step_prod (f := fun i => f i.succ.succ),
    prod_const,card_univ,Fintype.card_fin]
  rfl
abbrev Loc (n : ℕ) := Idx n × Pos
abbrev Shifts (n : ℕ) := Idx n → Pos
abbrev Draw (n : ℕ) := Idx n → Frame
abbrev Form (n : ℕ) := Counts n × Draw n
def size (s t : Form n) (i : Idx n) (h : Pos) :=
  overlap (flag s.1 i) (flag t.1 i) (s.2 i) (t.2 i) h
theorem prod_mean {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (f : I → A → ℚ) :
    (∑ a : I → A, ∏ i, f i (a i)) / (card (I → A) : ℚ) =
      ∏ i, (∑ x, f i x) / (card A : ℚ) := by
  rw [prod_div_distrib, Fintype.prod_sum f, prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow]
end Boost.Turn.Tilt

set_option maxRecDepth 8000
set_option maxHeartbeats 12000000
noncomputable section
open Finset
open Fintype (card)
namespace Boost.Turn.Tilt.TwoSided

private theorem bundle {x y : ℚ} {a b c d : ℕ} (hx : x * 2^a ≤ 2^b)
    (hy : y * 2^c ≤ 2^d) (hn : 0 ≤ y) : x*y*2^(a+c) ≤ 2^(b+d) := by
  rw [pow_add,pow_add,mul_mul_mul_comm]
  exact mul_le_mul hx hy (by positivity) (by positivity)


private def q : Fin 4 → ℚ := ![123718/100000,86603/100000,70107/100000,57736/100000]

private theorem qp : ∀ i, 0 ≤ q i := by decide +kernel

theorem localBound : ∀ (b c : Fin 4) (u v : Frame),
    (∑ h : Pos, (1/2:ℚ)^overlap b c u v h) / (card Pos : ℚ) ≤ q b * q c := by
  decide +kernel

private theorem scale {x : ℚ} {a b : ℕ} (m : ℕ) (hx : x^1000 * 2^a ≤ 2^b)
    (_hn : 0 ≤ x) : (x^m)^1000 * 2^(a*m) ≤ 2^(b*m) := by
  rw [← pow_mul, Nat.mul_comm m, pow_mul, pow_mul 2 a, ← mul_pow, pow_mul 2 b]
  exact pow_le_pow_left₀ (by positivity) hx _

variable {n : ℕ}
private def side (s : Form n) := ∏ i, q (flag s.1 i)

private theorem sideBound (s : Form n) : side s ^ 1000 ≤ (1/2:ℚ)^((500*171750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*n) := by
  unfold side
  rw [split_prod s.1 q, mul_pow, mul_pow, mul_pow]
  have h0 := scale (x := q 0) (a := 0) (b := 308) (21885978650801738288812829241120580574186442663003176897265665256699544844063221534914744309653012*n) (by decide +kernel) (qp 0)
  have h1 := scale (x := q 1) (a := 207) (b := 0) (119653231986396559634095295536258855101751005953971268329004095645134279759931835512140587780331649*n) (by decide +kernel) (qp 1)
  have h2 := scale (x := q 2) (a := 512) (b := 0) (64913683553058803636915969920144662990135399861793365917281859474556670337517517986013443054479009*n) (by decide +kernel) (qp 2)
  have h3 := scale (x := q 3) (a := 792) (b := 0) (43703482224401510809567177734742210887532645125461632071175632985082807429040830063032766896985816*n) (by decide +kernel) (qp 3)

  have h := bundle h0 (bundle h1 (bundle h2 h3 (by have := qp 3; positivity))
    (by have := qp 2; have := qp 3; positivity))
    (by have := qp 1; have := qp 2; have := qp 3; positivity)
  rw [one_div, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < 2^(308*(21885978650801738288812829241120580574186442663003176897265665256699544844063221534914744309653012*n)) by positivity)
  rw [one_mul, mul_assoc, ← pow_add]
  simp only [zero_mul, add_zero, zero_add] at h
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide) (by omega)) ?_) h
  have := qp 0
  have h1' := qp 1
  have h2' := qp 2
  have h3' := qp 3
  positivity

theorem anti (s t : Form n) :
    (∑ a : Shifts n, ∏ i, (1/2:ℚ)^size s t i (a i)) / (card (Shifts n) : ℚ) ≤ (1/2:ℚ)^(171750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*n) := by
  rw [prod_mean (fun i h => (1/2:ℚ)^size s t i h)]
  refine le_trans (b := ∏ i, q (flag s.1 i)*q (flag t.1 i)) ?_ ?_
  · apply prod_le_prod (fun i _ => by positivity)
    exact fun i _ => localBound _ _ (s.2 i) (t.2 i)
  rw [prod_mul_distrib]
  change side s * side t ≤ _
  apply le_of_pow_le_pow_left₀ (n := 1000) (by decide) (by positivity)
  rw [mul_pow]
  have hs : 0 ≤ side t := prod_nonneg (fun _ _ => qp _)
  refine (mul_le_mul (sideBound s) (sideBound t) (by positivity) (by positivity)).trans ?_
  rw [← pow_add, ← pow_mul]
  exact le_of_eq (congrArg (fun m : ℕ => (1/2:ℚ)^m) (by omega))

#print axioms anti

/-- Sum of any family of costs satisfying the pointwise arm bound in Shell.Dual. -/
theorem familyBound {J : Type} [Fintype J] (s t : J → Form n)
    (cost : J → Shifts n → ℚ) (hcost : ∀ j a, cost j a ≤
      2^(630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) * ∏ i, (1/2:ℚ)^size (s j) (t j) i (a i))
    (ht : card J ≤ 2^(43980750137441719304197615694173917115275403164846166623083395963833562479678350936628681387366816*n))
    {drop : ℕ} (hd : drop ≤ 127769249862558280695802384305826082884724596835153833376916604036166437520321649063371318612633184*n) :
    (∑ a, ∑ j, cost j a) / (card (Shifts n) : ℚ) ≤ 2^(630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n-drop) := by
  rw [sum_comm,sum_div]
  calc
    _ ≤ ∑ _j : J, (2:ℚ)^(630747422180377311706020041013041123298225234658172339591821966910969345092642766769367316621696601*n) * (1/2)^(171750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*n) := by
      apply sum_le_sum
      intro j _
      refine (div_le_div_of_nonneg_right (sum_le_sum fun a _ => hcost j a)
        (Nat.cast_nonneg _)).trans ?_
      rw [← mul_sum,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (anti _ _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ) |>.mpr ht) (by positivity)).trans ?_
      rw [Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← pow_add,one_div,inv_pow,← div_eq_mul_inv]
      apply (div_le_iff₀ (by positivity)).mpr
      rw [← pow_add]
      exact pow_le_pow_right₀ (by decide) (by omega)

#print axioms familyBound
end Boost.Turn.Tilt.TwoSided
