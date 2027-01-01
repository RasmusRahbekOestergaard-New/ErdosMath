import Submission.Close.Tensor.Shuffle
import Submission.Word3.Series

/-! Random access to a thin matrix whose first dimension is logarithmic
and whose second dimension is fixed. The position itself is computed. -/
set_option autoImplicit false
noncomputable section
namespace Close.Balance
open Word3.Ram

variable {X Y A : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {d : X → ℕ} {l J : ℕ} {i : (x : X) → Cells (d x) l}

structure Location (C : Context X) {d : X → ℕ} {l : ℕ}
    (i : (x : X) → Cells (d x) l) : Prop where
  row : NatFast C (fun x => (i x).1.val)
  col : NatFast C (fun x => (i x).2.val)

theorem Location.pull (h : Location C i) (e : Embeds E C π) :
    Location E (d := d ∘ π) (fun y => i (π y)) :=
  ⟨e.nat h.row,e.nat h.col⟩

theorem Location.linear (h : Location C i) (w : Width C d) :
    NatFast C (fun x => (column (d x) l (i x)).val) :=
  h.row.add (w.read.mul h.col)

theorem Location.of_linear (w : Width C d)
    (h : NatFast C (fun x => (column (d x) l (i x)).val)) : Location C i := by
  have hd : ∀ x, 0 < d x := fun x => Nat.zero_lt_of_lt (i x).1.isLt
  constructor
  · apply (h.mod w.read hd).change
    intro x
    rw [column_val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (i x).1.isLt]
  · apply (h.div w.read).change
    intro x
    rw [column_val,Nat.add_mul_div_left _ _ (hd x),Nat.div_eq_of_lt (i x).1.isLt,zero_add]

theorem Location.decode (w : Width C d) (u : (x : X) → Fin (l*d x))
    (h : NatFast C (fun x => (u x).val)) :
    Location C (d := d) (fun x => (column _ _).symm (u x)) := by
  apply Location.of_linear w
  simpa only [Equiv.apply_symm_apply] using h

def Read (C : Context X) (d : X → ℕ) {l : ℕ}
    (f : (x : X) → Cells (d x) l → A) :=
  Series C (N := d) (fun x i j => f x (i,j))

variable {f : (x : X) → Cells (d x) l → A}

theorem Read.pull (h : Read C d f) (e : Embeds E C π) :
    Read E (d ∘ π) (fun y => f (π y)) :=
  Series.pull h e

theorem Read.at_cell (h : Read C d f) (p : Location C i) :
    Static C (fun x => f x (i x)) := by
  have row := Series.read h (fun x => (i x).1) p.row
  have col : Static C (fun x => (i x).2) := Static.decode Fin.val Fin.val_injective p.col
  exact (col.pair row).map (fun z => z.2 z.1)

theorem cell_sum (w : Width C d) (v : (x : X) → Cells (d x) l → ℕ)
    (h : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      ∀ j : (y : Y) → Cells (d (π y)) l, Location E (d := d ∘ π) j →
        NatFast E (fun y => v (π y) (j y))) :
    NatFast C (fun x => ∑ j, v x j) := by
  have s : NatFast C (fun x => ∑ u : Fin (l*d x), v x ((column _ _).symm u)) := by
    refine NatFast.sum (w.left l).read (w.left l).short.tiny ?_
    intro Y E π e u hu
    exact h e _ (Location.decode (w.pull e) u hu)
  exact s.change (fun x => (column (d x) l).symm.sum_comp (v x))

end Close.Balance
