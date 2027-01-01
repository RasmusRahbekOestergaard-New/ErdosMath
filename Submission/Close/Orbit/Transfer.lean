import Submission.Close.Orbit.Arrange

/-! The old-frame gap of the constructed action equals the exact
missing-bit count used by the dictionary. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Close.Orbit
open Close.Physical Close.Physical.Nine Finset
open Shape
open Word3.Orbit
open scoped BigOperators
open scoped Classical
open Close.Space Close.Assign.Place
attribute [-instance] Close.Space.planeEq
set_option synthInstance.maxSize 8192
variable {I G T X : Type} [Fintype I] [Fintype X] [DecidableEq X]
    [AddCommGroup T] [AddCommGroup G] {k : ℕ}
    (D : Seeds I X T k) (E : G ≃+ T × Tail X)

def action : Motion G T I Plane where
  tag := (AddMonoidHom.fst _ _).comp E.toAddMonoidHom
  move := (matrix D.1 (K := ZMod 3)).toAddMonoidHom.comp
    ((AddMonoidHom.snd _ _).comp E.toAddMonoidHom)

theorem gap_count (a b : Pattern) (r : Plane) :
    (univ.filter (fun j : Plane => j ∈ (site a).points ∧ j+r ∉ (site b).points)).card =
      cross a b r := by
  rw [← lost]
  let f := fun j : Plane => r+j
  have bij : Function.Injective f := add_right_injective r
  rw [← card_image_of_injective _ bij]
  congr 1
  ext j
  rw [mem_image,mem_sdiff,mem_shift]
  constructor
  · rintro ⟨y,h,rfl⟩
    obtain ⟨u,v⟩ := (mem_filter.mp h).2
    simpa [f,add_comm] using And.intro u v
  · rintro ⟨u,v⟩
    refine ⟨j-r,mem_filter.mpr ⟨mem_univ _,u,?_⟩,?_⟩
    · simpa using v
    · unfold f
      abel

theorem crossing (g : G) (t : T) :
    missing (plan D) (action D E) g t =
      crossings (D.2 t) (D.2 (t+(E g).1)) (matrix D.1 (E g).2) := by
  rw [missing,card_filter,Fintype.sum_prod_type,crossings]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter]
  apply Eq.trans _ (gap_count _ _ _)
  apply congrArg Finset.card
  ext j
  rw [@Finset.mem_filter _ _ _ _ _]
  unfold gap Close.Physical.Nine.source
  rw [@decide_eq_true_eq _ _, @decide_eq_false_iff_not _ _]
  simp [plan,action,Motion.forward]

variable [Fintype T] [Fintype G] [DecidableEq T] [DecidableEq I]

theorem exact_average (p : Bool) :
    (𝔼 g : G, 𝔼 t : T, base p ^ missing (plan D) (action D E) g t) = score D p := by
  rw [expect_comm]
  apply avg_congr
  intro t
  let f (u : T × Tail X) := base p ^ crossings (D.2 t) (D.2 u.1) (matrix D.1 u.2)
  rw [← avg_pair f]
  let e := E.toEquiv.trans (Equiv.prodCongr (Equiv.addLeft t) (Equiv.refl _))
  exact Fintype.expect_equiv e _ f fun g => by rw [crossing] <;> rfl

theorem sum_moments (p : Bool) :
    (∑ g : G, ∑ t : T, base p ^ missing (plan D) (action D E) g t) =
      score D p * Fintype.card T * Fintype.card G := by
  rw [← exact_average D E p]
  simp_rw [Fintype.expect_eq_sum_div_card,div_eq_mul_inv,← sum_mul]
  have ht : 0 < (Fintype.card T : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hg : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  field_simp

theorem holes_eq : (holes (plan D) (action D E) : ℝ) =
    score D true * Fintype.card T * Fintype.card G := by
  rw [← sum_moments D E true]
  simp [Close.Assign.Place.holes,Close.Assign.Place.hidden,base]

theorem views_eq : (views (plan D) (action D E) : ℝ) =
    2^Fintype.card (I × Plane) * (score D false * Fintype.card T * Fintype.card G) := by
  rw [← sum_moments D E false]
  simp only [Close.Assign.Place.views,Close.Assign.Place.visible,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat,mul_sum]
  refine sum_congr rfl fun g _ => sum_congr rfl fun t _ => ?_
  have h : missing (plan D) (action D E) g t ≤ Fintype.card (I × Plane) := card_le_univ _
  simp only [base,Bool.false_eq_true,ite_false,div_pow,one_pow,← mul_div_assoc,mul_one]
  rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel h]

end Close.Orbit
