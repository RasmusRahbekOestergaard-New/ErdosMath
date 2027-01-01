import Submission.Close.Join.Schedule

/-! Execute an array program and then run the sparse updater on its
installed output. The second stage may overwrite the first stage's
scratch area. The initial output is never copied or cleared. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Join
open Word3 Word3.Ram BOne.Arrays

theorem in_place {X : Type} {C : Context X} {M S T W L : X → ℕ}
    {a f : (x : X) → Fin (M x) → ℤ}
    (h : Paid C S T a) (g : Adds C W L f) :
    Paid C (fun x => max (S x) (M x+W x)) (fun x => T x+L x) (plus a f) := by
  let R := fun x => max (S x) (M x+W x)
  have first : Paid C R T a := h.enlarge (fun _ => le_max_left _ _) (fun _ => le_rfl)
  refine ⟨first.large,?_,?_⟩
  · obtain ⟨b,hb⟩ := h.word
    obtain ⟨d,hd⟩ := g.word
    exact ⟨b+d+1,fun x i => (Int.natAbs_add_le _ _).trans
      (plus_bound (size_two _) (hb x i) (hd x i))⟩
  intro Y E π e B hb room
  have fit (y) : B y + (M (π y)+W (π y)) ≤ B y + R (π y) :=
    Nat.add_le_add_left (le_max_right _ _) _
  have area : Fill.Free E B (band (M ∘ π) (W ∘ π)) := sub room (fun _ => le_rfl) fit
  have low : Fill.Free E B (M ∘ π) :=
    sub area (fun _ => le_rfl) (fun _ => Nat.add_le_add_left (Nat.le_add_right ..) _)
  have init := first.code e hb room
  refine init.seq (g.run e hb area (fun y => a (π y)) (h.word.pull e))
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro x D m y _ r
    obtain ⟨p,q⟩ := low.place r.1
    exact ⟨r.1,p,q,r.2.2⟩
  · intro x D m y z _ r u
    refine ⟨u.1,?_,u.2.2⟩
    intro i hi outside
    exact (u.2.1 i hi (outside.imp_right ((fit x).trans))).trans (r.2.1 i hi outside)

end Close.Join

namespace Close.Join.Sheet
open Close.Color Face.Rows Face.Rows.Table BOne.Mixed BOne.Arrays Finset
open Word3 Word3.Ram

variable {X H E U W D : Type} {F V : D → Type} {l J : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W]
    [Fintype D] [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]
    [∀ t, Nonempty (F t)] [∀ t, Nonempty (V t)]
    (S : Sheet l J H E U D F V)
    {C : Context X} {n T : X → ℕ} {L : (x : X) → Grid (n x) H E U W}
    {t : (x : X) → Ax (n x) D}

def negative {d : ℕ} (L : Grid d H E U W) : Grid d H E U W :=
  { L with a := fun i => -L.a i }

theorem Banks.negative (r : Banks C n L) :
    Banks C n (fun x => Sheet.negative (L x)) := by
  intro Y B π e z a b
  have u := r e z a b
  have left := ((Fast.const B 0).sub u.a).change
    (g := fun y => -(L (π y)).a (z y)) (fun _ => zero_sub _)
  exact ⟨left,u.b,u.leftU,u.rightU,u.targetU,u.leftW,u.rightW,u.targetW⟩

theorem negate_contents {d : ℕ} (L : Grid d H E U W) (x y : Ax d (Key H E U)) :
    contents (negative L) x y = -contents L x y := by
  rw [contents,contents,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  let a := (row y).1 - (col y,j)
  let b := (col y,j)
  by_cases h : L.pass (row x).1 a b (row y).2
  · have hn : (negative L).pass (row x).1 a b (row y).2 := h
    unfold Table.entry
    rw [if_pos hn,if_pos h]
    exact neg_mul _ _
  · have hn : ¬ (negative L).pass (row x).1 a b (row y).2 := h
    unfold Table.entry
    rw [if_neg hn,if_neg h,neg_zero]

theorem negate_deduction {d : ℕ} (L : Grid d H E U W) (T : ℕ)
    (i : Fin (Requests d H E)) :
    S.deduction (negative L) T i = -S.deduction L T i := by
  rw [deduction,deduction,← sum_neg_distrib]
  apply sum_congr rfl
  intro z _
  rw [pay,pay,negate_contents]
  have eq : S.useful (negative L) z ↔ S.useful L z := Iff.rfl
  rw [eq]
  by_cases ok : S.useful L z
  · simp only [if_pos ok,mul_neg,delta]
    split <;> simp
  · simp [ok]

variable [Nonempty D]

theorem subtract (w : Width C n) (r : Banks C n L) (p : NatFast C T)
    {room work : X → ℕ} {a : (x : X) → Fin (Requests (n x) H E) → ℤ}
    (init : Paid C room work a) :
    Paid C (fun x => max (room x) (Requests (n x) H E + reserve H E U W F (n x)))
      (fun x => work x + S.effort (L x) (T x)) (M := fun x => Requests (n x) H E)
      (fun x i => a x i - S.deduction (L x) (T x) i) := by
  apply (in_place init (S.accumulate w r.negative p)).replace
  intro x i
  exact (congrArg (a x i + ·) (S.negate_deduction (L x) (T x) i)).trans (sub_eq_add_neg ..).symm

end Close.Join.Sheet
