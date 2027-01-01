import Submission.Close.Select.Mean

/-! A prefix consists of completed blocks, one possible partial block
and empty blocks. The count of tested field coordinates is global. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Choose
open Close.Color Close.Join Close.Join.Sheet Close.Score Word3 Word3.Rank Finset

structure Coordinates (p h a b : ℕ) (H E U W : Type)
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W] where
  pos : (H × E) ≃+ Dig p h
  front : U ≃+ Dig p a
  tail : W ≃+ Dig p b

variable {p d h a b : ℕ} [Fact p.Prime] {H E U W : Type}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    (B : Coordinates p h a b H E U W)

def flatten {A : Type} [AddCommGroup A] (e : A ≃+ Dig p a) (d : ℕ) :
    Ax d A ≃+ Dig p (d*a) where
  toFun x := (Slices.group a d (ZMod p)).symm (fun i => e (x i))
  invFun y i := e.symm (Slices.group a d (ZMod p) y i)
  left_inv x := by simp only [Equiv.apply_symm_apply,AddEquiv.symm_apply_apply]
  right_inv y := by simp only [AddEquiv.apply_symm_apply,Equiv.symm_apply_apply]
  map_add' x y := by
    funext i
    let r := (finProdFinEquiv (m := d) (n := a)).symm i
    change e (x r.1 + y r.1) r.2 = e (x r.1) r.2 + e (y r.1) r.2
    rw [map_add]
    rfl

theorem flat_at {A : Type} [AddCommGroup A] (e : A ≃+ Dig p a)
    (x : Ax d A) (i : Fin d) (j : Fin a) :
    flatten e d x (finProdFinEquiv (i,j)) = e (x i) j := by
  change (Slices.group a d (ZMod p)
    ((Slices.group a d (ZMod p)).symm (fun i => e (x i)))) i j = _
  rw [Equiv.apply_symm_apply]

def Coordinates.position (d : ℕ) : Position d H E ≃+ Dig p (d*h) :=
  let e : Position d H E ≃+ Ax d (H × E) := {
    toFun := fun z i => (z.1 i,z.2 i)
    invFun := fun v => (fun i => (v i).1,fun i => (v i).2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }
  e.trans (flatten B.pos d)

def modes (d t r : ℕ) : Ax d (Fin (t+1)) :=
  fun i => ⟨min t (r-t*i.val),Nat.lt_succ_of_le (min_le_left _ _)⟩

def agrees {s : ℕ} (r : ℕ) (x y : Dig p s) := ∀ i, i.val < r → x i = y i

def partialEq {A : Type} [AddCommGroup A] (e : A ≃+ Dig p a)
    (r : Fin (a+1)) (x y : A) :=
  ∀ j : Fin a, j.val < r.val → e x j = e y j

theorem prefix_iff {A : Type} [AddCommGroup A] (e : A ≃+ Dig p a)
    (r : ℕ) (x y : Ax d A) :
    (∀ i, partialEq e (modes d a r i) (x i) (y i)) ↔
    agrees r (flatten e d x) (flatten e d y) := by
  have c (i : Fin d) (j : Fin a) :
      j.val < (modes d a r i).val ↔ (finProdFinEquiv (i,j)).val < r := by
    change j.val < min a (r-a*i.val) ↔ j.val+a*i.val < r
    omega
  constructor
  · intro h k
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    rw [flat_at,flat_at]
    exact fun h' => h i j ((c i j).mpr h')
  · intro h i j hj
    simpa only [flat_at] using h (finProdFinEquiv (i,j)) ((c i j).mp hj)

theorem prefix_zero {s : ℕ} (x y : Dig p s) : agrees 0 x y := fun _ h => (Nat.not_lt_zero _ h).elim

theorem prefix_full {s : ℕ} (x y : Dig p s) : agrees s x y ↔ x = y :=
  ⟨fun h => funext fun i => h i i.isLt,fun h _ _ => congrFun h _⟩

theorem prefix_step {s : ℕ} (i : Fin s) (x y : Dig p s) :
    agrees (i.val+1) x y ↔ agrees i.val x y ∧ x i = y i := by
  constructor
  · exact fun h => ⟨fun j k => h j (by omega),h i (by omega)⟩
  · rintro ⟨h,e⟩ j hj
    by_cases p : j.val < i.val
    · exact h j p
    · rwa [show j = i from Fin.ext (by omega)]

end Close.Choose
