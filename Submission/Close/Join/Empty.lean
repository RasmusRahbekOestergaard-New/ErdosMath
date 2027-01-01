import Submission.Close.Join.Marking

/-! At depth zero all colors are empty words and there is a single
request. The cut at zero contributes no term, so a separate constant
time update supplies the one product. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Color.Marking
open Close.Join Close.Join.Sheet Face.Rows Face.Rows.Table Close.Balance Finset
open Word3 Word3.Ram BOne.Arrays

variable {P A E U W G O : Type} {l J d : ℕ}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [AddCommGroup G] [Fintype G] [Fintype P] [Fintype A] [Fintype E] [Fintype U] [Fintype W]
    (M : Marking P A E U G O)
variable {D : Type} {F V : D → Type} [Fintype D] [Nonempty D]
    [∀ t, Fintype (F t)] [∀ t, Fintype (V t)] [∀ t, Nonempty (F t)] [∀ t, Nonempty (V t)]
    (S : Sheet l J (High l P A) (Ax l E) (Ax l U) D F V)

def first (l d : ℕ) (P A E : Type) [AddCommGroup P] [AddCommGroup A] [AddCommGroup E]
    [Fintype P] [Fintype A] [Fintype E] : Fin (Address.count l P A E d) :=
  ⟨0,pow_pos Fintype.card_pos _⟩

def unitTerm (L : PackedGrid d l P A E U W) :=
  delta (first l d P A E) (if d = 0 then L.a 0 * L.b 0 else 0)

theorem empty (L : PackedGrid 0 l P A E U W) (o : Fin (Address.count l P A E 0)) :
    unitTerm L o = answerAt L o := by
  have single : o = first l 0 P A E := by
    apply Fin.ext
    have h := o.isLt
    simp only [Address.count,pow_zero] at h
    change o.val = 0
    omega
  have ok (x y z) : L.original x y z := ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  have uniq (x : PackedPos 0 l P A E) : x = 0 := Subsingleton.elim _ _
  rw [unitTerm,delta,if_pos single,if_pos rfl]
  simp only [answerAt,Table.answer,if_pos (ok _ _ _)]
  rw [sum_eq_single_of_mem (0 : MatrixWord 0 l E) (mem_univ _) (fun i _ h =>
    (h (Subsingleton.elim _ _)).elim)]
  exact congrArg₂ (· * ·) (congrArg L.a (uniq _)).symm (congrArg L.b (uniq _)).symm

theorem for_all_depths (e : M.Complete S) (L : PackedGrid d l P A E U W)
    (g : ℕ) (hg : 0 < g) (o : Fin (Address.count l P A E d)) :
    (M.layout.mixedTable J g id L o - S.deduction L (g*d) o) + unitTerm L o =
      answerAt L o := by
  by_cases z : d = 0
  · subst d
    rw [empty]
    simp [Layout.mixedTable,Layout.combined,Table.mixed,Layout.coefficient,
      deduction,pay,coeff,Face.Kernel.K,Face.Kernel.cut,delta]
  · rw [M.corrected S e L g (Nat.mul_pos hg (Nat.pos_of_ne_zero z)) o]
    simp [unitTerm,z,delta]

theorem unit_run {X : Type} {C : Context X} {n : X → ℕ}
    {L : (x : X) → PackedGrid (n x) l P A E U W}
    (w : Width C n) (r : Ready C n L) :
    Adds C (fun _ => 0) (fun _ => 1) (M := fun x => Address.count l P A E (n x))
      (fun x => unitTerm (L x)) := by
  have p : Coordinate C (n := n) (fun x => (0 : PackedPos (n x) l P A E)) :=
    ⟨⟨fun _ _ _ => Static.const _ 0⟩,⟨fun _ _ _ => Static.const _ 0⟩⟩
  have a := r C.self _ p
  exact single_update (M := fun x => Address.count l P A E (n x))
    (j := fun x => first l (n x) P A E)
    (NatFast.const C 0) (Fast.ite (w.read.eq (.const C 0)) (a.left.mul a.right) (.const C 0))

end Close.Color.Marking
