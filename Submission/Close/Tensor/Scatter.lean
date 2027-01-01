import Submission.Close.Tensor.Color

noncomputable section
open scoped Classical
namespace Close.Color
open Face.Rows Face.Rows.Table Finset Word3.Denom

variable {d : ℕ} {H E U W V C : Type}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype V]

def rows (key : V → Key H E U) (v : Ax d V) : Row (Ax d H) (Ax d E) (Ax d U) :=
  (((fun i => (key (v i)).1.1.1), fun i => (key (v i)).1.1.2), fun i => (key (v i)).1.2)

def cols (key : V → Key H E U) (v : Ax d V) : Ax d H := fun i => (key (v i)).2

def mass (pay : C → V → ℤ) (o : Ax d C) (v : Ax d V) : ℤ :=
  ∏ i, pay (o i) (v i)

def inject (f : Position d H E → Ax d U) (g : Position d H E → Ax d W) :
    Position d H E ↪ Ax d (Letter H E U W) where
  toFun z i := ((z.1 i, z.2 i, f z i), g z i)
  inj' x y e :=
    Prod.ext (funext fun i => congrArg (fun q : Letter H E U W => q.1.1) (congrFun e i))
      (funext fun i => congrArg (fun q : Letter H E U W => q.1.2.1) (congrFun e i))

variable (L : Grid d H E U W)

def emitA := inject L.leftU L.leftW
def emitB := inject L.rightU L.rightW

def request (o : Ax d C) (z : Position d H E) : Ax d (C × W) :=
  fun i => (o i, L.targetW z i)

theorem accepted (key : V → Key H E U) (v : Ax d V) (x y z : Position d H E) :
    (∀ i, key (v i) = join (emitA L x i) (emitB L y i) ∧
        (emitA L x i).2 + (emitB L y i).2 = L.targetW z i) ↔
    y.1 = cols key v ∧ x = (rows key v).1 - y ∧ L.pass z x y (rows key v).2 := by
  rw [eq_sub_iff_add_eq]
  constructor
  · intro h
    have p (i : Fin d) := (h i).1.symm
    refine ⟨funext fun i => congrArg (fun q : Key H E U => q.2) (p i), ?_, ?_, ?_⟩
    · exact Prod.ext
        (funext fun i => congrArg (fun q : Key H E U => q.1.1.1) (p i))
        (funext fun i => congrArg (fun q : Key H E U => q.1.1.2) (p i))
    · exact funext fun i => congrArg (fun q : Key H E U => q.1.2) (p i)
    · exact funext fun i => (h i).2
  · rintro ⟨right, pos, front, tail⟩ i
    have high := congrFun (congrArg Prod.fst pos) i
    have low := congrFun (congrArg Prod.snd pos) i
    exact ⟨(Prod.ext (Prod.ext (Prod.ext high low) (congrFun front i)) (congrFun right i)).symm,
      congrFun tail i⟩

/-- This is the step that permits arbitrary front and tail functions of
the full position. No separability premise is used for the data. -/
theorem coefficients (key : V → Key H E U) (pay : C → V → ℤ) (o : Ax d C)
    (x y z : Position d H E) :
    (∏ i, g key pay (emitA L x i) (request L o z i) (emitB L y i)) =
      ∑ v : Ax d V, if y.1 = cols key v ∧ x = (rows key v).1 - y ∧
        L.pass z x y (rows key v).2 then mass pay o v else 0 := by
  unfold g
  rw [Fintype.prod_sum (κ := fun _ : Fin d => V)]
  refine sum_congr rfl fun v _ => ?_
  simp only [request]
  by_cases hh : y.1 = cols key v ∧ x = (rows key v).1 - y ∧ L.pass z x y (rows key v).2
  · rw [if_pos hh]
    exact prod_congr rfl fun i _ => if_pos ((accepted L key v x y z).mpr hh i)
  · rw [if_neg hh]
    obtain ⟨i,hi⟩ := not_forall.mp (mt (accepted L key v x y z).mp hh)
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem scatter_sum {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (e : A ↪ X) (f : B ↪ Y) (a : A → ℤ) (b : B → ℤ)
    (t : X → Y → ℤ) :
    (∑ x, ∑ y, t x y * pad e a x * pad f b y) =
      ∑ i, ∑ j, t (e i) (f j) * a i * b j := by
  calc
    _ = ∑ x, ∑ j, t x (f j) * pad e a x * b j := by
      exact sum_congr rfl fun x _ => pad_mul f b (fun y => t x y * pad e a x)
    _ = _ := by
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_mul, ← sum_mul, pad_mul e a (fun x => t x (f j))]

variable [Fintype H] [Fintype E] [Fintype U] [Fintype W]

def leftData := pad (emitA L) L.a
def rightData := pad (emitB L) L.b

theorem left_cap {N : ℕ} (ha : ∀ z, (L.a z).natAbs ≤ N) (i) :
    (leftData L i).natAbs ≤ N := pad_bounded (emitA L) ha i

theorem right_cap {N : ℕ} (hb : ∀ z, (L.b z).natAbs ≤ N) (i) :
    (rightData L i).natAbs ≤ N := pad_bounded (emitB L) hb i

end Close.Color
