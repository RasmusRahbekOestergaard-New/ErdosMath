import Submission.Close.Outer.Service

/-! Convert one field vector of length db to the pair of front and
tail color vectors. The query index is preserved verbatim. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Color Word3.Rank Finset
namespace Tables

variable {p d n b c : ℕ} [Fact p.Prime] {H E : Type}
    [AddCommGroup H] [AddCommGroup E] [Fintype H] [Fintype E]

open Face.Rows Face.Rows.Table
namespace Ink

variable {U W : Type} [AddCommGroup U] [AddCommGroup W]
    (e : U × W ≃+ Dig p b) (u : Ink p d (d*b) H E)

def pair (z : Position d H E) : Loc d H E := fun i => (z.1 i,z.2 i)
def first (v : Dig p (d*b)) : Ax d U := fun i => ((Choose.flatten e d).symm v i).1
def second (v : Dig p (d*b)) : Ax d W := fun i => ((Choose.flatten e d).symm v i).2

theorem combined (x y z : Dig p (d*b)) :
    first e x + first e y = first e z ∧ second e x + second e y = second e z ↔ x+y-z = 0 := by
  rw [sub_eq_zero,← (Choose.flatten e d).symm.injective.eq_iff,map_add]
  constructor
  · rintro ⟨h,k⟩
    exact funext fun i => Prod.ext (congrFun h i) (congrFun k i)
  · exact fun h => ⟨funext fun i => congrArg Prod.fst (congrFun h i),
      funext fun i => congrArg Prod.snd (congrFun h i)⟩

def paint : Grid d H E U W where
  F z := first e (u.left (pair z))
  G z := first e (u.right (pair z))
  D z := first e (u.target (pair z))
  FW z := second e (u.left (pair z))
  GW z := second e (u.right (pair z))
  DW z := second e (u.target (pair z))
  a z := u.f (pair z)
  b z := u.g (pair z)
  T := 0
  S := 0
  offset := 0

theorem raw (q : Query d H E) :
    (u.paint e).answer (fun i => (q i).1.1,fun i => (q i).1.2) (fun i => (q i).2) =
      u.query q := by
  unfold Table.answer query
  apply sum_congr rfl
  intro k _
  change (@ite ℤ (first e (u.left (fst q k)) + first e (u.right (snd q k)) = first e (u.target (dest q)) ∧
      second e (u.left (fst q k)) + second e (u.right (snd q k)) = second e (u.target (dest q))
      ) (Classical.propDecidable _) (u.f (fst q k)*u.g (snd q k)) 0) = _
  unfold term residual; simp only [combined]

variable {P A : Type} [AddCommGroup P] [AddCommGroup A] [Fintype P] [Fintype A]
    [Fintype U] [Fintype W] {l : ℕ}
    (v : (Ax l U × Ax l W) ≃+ Dig p b)
    {X : Type} {C : Context X} {m : X → ℕ}

theorem output_eq (t : Ink p d (d*b) (High l P A) (Ax l E))
    (i : Fin (Address.count l P A E d)) :
    Marking.answerAt (t.paint v) i = t.output i := t.raw v (key i)

theorem palette {t : (x : X) → Ink p (m x) (m x*b) (High l P A) (Ax l E)}
    (h : Access C m (fun x => m x*b) t) :
    Ready C m (fun x => (t x).paint v) := by
  intro Y B π i z hz
  have a := h i (fun y => pair (z y)) (hz.high.pair hz.low)
  have x := Coordinates.read_flat v a.left
  have y := Coordinates.read_flat v a.right
  have w := Coordinates.read_flat v a.target
  refine ⟨a.f,a.g,?_,?_,?_,?_,?_,?_⟩
  · exact (x.map Prod.fst).change fun _ => (add_zero _).symm
  · exact (y.map Prod.fst).change fun _ => by simp only [rightU,paint,AddMonoidHom.zero_apply,add_zero] <;> rfl
  · exact (w.map Prod.fst).change fun _ => by simp only [targetU,paint,AddMonoidHom.zero_apply,add_zero] <;> rfl
  · exact (x.map Prod.snd).change fun _ => (add_zero _).symm
  · exact (y.map Prod.snd).change fun _ => (add_zero _).symm
  · exact (w.map Prod.snd).change fun _ => (add_zero _).symm

end Ink
end Tables
end Close.Outer
