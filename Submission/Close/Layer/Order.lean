import Submission.Close.Layer.Cells

/-! Machine access to the stable permutation. The inverse costs one
scan of the cells. The forward permutation scans at most twice nested.
Both loops are over a logarithmic width. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Close.Balance
open Word3.Ram Finset

variable {X A : Type} {C : Context X} {d : X → ℕ} {l J : ℕ}
    {i : (x : X) → Cells (d x) l} {f : (x : X) → Cells (d x) l → Fin J}

theorem ticket_read (w : Width C d) (h : Read C d f) (p : Location C i) :
    NatFast C (fun x => ticket (f x) (i x)) :=
  (p.linear w).add ((w.left l).read.mul (h.at_cell p Fin.val))

theorem slot_read (w : Width C d) (h : Read C d f) (p : Location C i) :
    NatFast C (fun x => (slot (f x) (i x)).val) := by
  have s := cell_sum w
    (fun x (j : Cells (d x) l) => boolNat (ticket (f x) j < ticket (f x) (i x)))
    (fun ⦃_ _ _⦄ e _ q =>
      (ticket_read (w.pull e) (h.pull e) q).lt (e.nat (ticket_read w h p)))
  apply s.change
  intro x
  simp [slot, before, boolNat, ← sum_filter]

theorem backward (w : Width C d) (h : Read C d f) (p : Location C i) :
    Location C (d := d) (fun x => (perm (f x)).symm (i x)) := by
  apply Location.of_linear w
  simp only [rank_of]
  exact slot_read w h p

theorem found {m : ℕ} (v : Cells m l → Fin J) (a b : Cells m l) :
    (slot v b).val = (column m l a).val ↔ b = perm v a := by
  rw [← placed v a]
  exact Fin.ext_iff.symm.trans (slot_injective v).eq_iff

theorem forward (w : Width C d) (h : Read C d f) (p : Location C i) :
    Location C (d := d) (fun x => perm (f x) (i x)) := by
  apply Location.of_linear w
  have s := cell_sum w
    (fun x (j : Cells (d x) l) =>
      if (slot (f x) j).val = (column _ _ (i x)).val then (column _ _ j).val else 0)
    (fun ⦃_ E _⦄ e _ q => NatFast.ite
      ((slot_read (w.pull e) (h.pull e) q).eq (e.nat (p.linear w)))
      (q.linear (w.pull e)) (NatFast.const E 0))
  apply s.change
  intro x
  simp [found]

variable {a : (x : X) → Color.MatrixWord (d x) l A}

theorem rearrange [Fintype A] (w : Width C d) (h : Read C d f)
    (v : Series C (N := d) a) :
    Series C (N := d) (fun x => Color.shuffle (perm (f x)) A (a x)) := by
  constructor
  intro Y E π e j hj
  apply Static.pi
  intro b
  have r : Read C d (l := l) (fun x k => a x k.1 k.2) := v
  have p : Location E (d := d ∘ π) (l := l) (fun y => (j y,b)) :=
    ⟨hj,NatFast.const E b.val⟩
  exact (r.pull e).at_cell (forward (w.pull e) (h.pull e) p)

theorem undo [Fintype A] (w : Width C d) (h : Read C d f)
    (v : Series C (N := d) a) :
    Series C (N := d) (fun x => (Color.shuffle (perm (f x)) A).symm (a x)) := by
  constructor
  intro Y E π e j hj
  apply Static.pi
  intro b
  have r : Read C d (l := l) (fun x k => a x k.1 k.2) := v
  have p : Location E (d := d ∘ π) (l := l) (fun y => (j y,b)) :=
    ⟨hj,NatFast.const E b.val⟩
  exact (r.pull e).at_cell (backward (w.pull e) (h.pull e) p)

end Close.Balance
