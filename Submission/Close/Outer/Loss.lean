import Submission.Close.Outer.OneDigit

/-! The auxiliary one-coordinate scan costs p² calls, a constant for
the fixed prime field. All the digits reuse the same accumulation area. -/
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
open FilterRows

variable {p d n b c : ℕ} [Fact p.Prime] {H E : Type}
    [AddCommGroup H] [AddCommGroup E] [Fintype H] [Fintype E]

variable {X Y : Type} {C : Context X} {B : Context Y} {π : Y → X}
    {D : Charge X} {m t : X → ℕ}

variable {k : ℕ} {s w j : X → ℕ}
    {u : (x : X) → Ink p (m x) (w x) H E}
    {r : (x : X) → Plan p (w x) (s x)}

theorem read_probe (n : Width C w) (b : NatFast C s) (a : FilterRows.Read C w s r)
    (l : NatFast C j) (i : (x : X) → Fin (w x)) (hi : NatFast C (fun x => (i x).val))
    (test : Bool) {z : (x : X) → Dig p (w x)} (hz : Series C z) :
    Series C (N := fun x => s x+1) (fun x => Ink.probe (r x) (j x) (i x) test (z x)) := by
  have t : Series C (N := fun _ => 1)
      (fun x _ => if test then z x (i x) else 0) := by
    constructor
    intro Y B π e _ _
    exact (hz.read i hi).pull e |>.map (fun v => if test then v else 0)
  exact (FilterRows.image n a l hz).append t b

theorem Access.tally (h : Access C m w u) (n : Width C w) (b : NatFast C s)
    (a : FilterRows.Read C w s r) (l : NatFast C j)
    (i : (x : X) → Fin (w x)) (hi : NatFast C (fun x => (i x).val)) (test : Bool) :
    Access C m (fun x => s x+1) (fun x => (u x).tally (r x) (j x) (i x) test) := by
  intro Y B π e z hz
  have v := h e z hz
  have d := BOne.MenuCode.Codes.pull a e
  have c := e.nat l
  refine ⟨read_probe (n.pull e) (e.nat b) d c (fun y => i (π y)) (e.nat hi) test v.left,
    read_probe (n.pull e) (e.nat b) d c (fun y => i (π y)) (e.nat hi) test v.right,
    read_probe (n.pull e) (e.nat b) d c (fun y => i (π y)) (e.nat hi) test v.target,
    Fast.const B 1,Fast.const B 1⟩

theorem Access.project (h : Access C m w u) (n : Width C w)
    (a : FilterRows.Read C w s r) (l : NatFast C j) :
    Access C m s (fun x => (u x).transform (FilterRows.project (r x) (j x))) := by
  intro Y B π e z hz
  have v := h e z hz
  exact ⟨FilterRows.image (n.pull e) (BOne.MenuCode.Codes.pull a e) (e.nat l) v.left,
    FilterRows.image (n.pull e) (BOne.MenuCode.Codes.pull a e) (e.nat l) v.right,
    FilterRows.image (n.pull e) (BOne.MenuCode.Codes.pull a e) (e.nat l) v.target,v.f,v.g⟩

def digitRoom (k : ℕ) := (k+1+3)+((k+1+3)+1)
def lossRoom (k : ℕ) := digitRoom k+3

theorem Service.digit (h : Service C D k p H E m s)
    (v : Access C m w u) (n : Width C w) (a : FilterRows.Read C w s r) (l : NatFast C j)
    (i : (x : X) → Fin (w x)) (hi : NatFast C (fun x => (i x).val)) :
    Pay C D (digitRoom k) (M := size H E m)
      (fun x => (u x).diff (r x) (j x) (i x)) := by
  have machine := h.extend (Width.const C 1)
  have go (t : Bool) := (machine.start (v.tally n h.digits.read a l i hi t)).tiny
    (Tiny.const C.n (batches p 1))
  refine (go false).use (b := (k+1+3)+1) h.live ?_
  intro Y B π e x
  refine ((go true).pull e).map (h.live.pull e) (e.nat h.read) (fun _ => h.fits _) ?_
  intro Z A ρ g y Z' A' σ f z hz
  exact (x (g.chain f) z hz).sub (y f z hz)

theorem Service.errors (h : Service C D k p H E m s)
    (v : Access C m w u) (n : Width C w) (hw : ∀ x, 1 ≤ w x)
    (a : FilterRows.Read C w s r) (l : NatFast C j) :
    Pay C D (lossRoom k) (M := size H E m)
      (fun x i => ((u x).error (r x) (j x) (key i) : ℤ)) := by
  let f := fun x => (u x).diff (r x) (j x)
  refine (Pay.series (u := f) (a := digitRoom k) h.live n h.read hw h.fits ?_).replace ?_
  · intro Y B π e i hi
    exact (h.pull e).digit (v.pull e) (n.pull e) (BOne.MenuCode.Codes.pull a e) (e.nat l) i hi
  · intro x i
    exact (u x).difference_sum (r x) (j x) i

end Tables
end Close.Outer
