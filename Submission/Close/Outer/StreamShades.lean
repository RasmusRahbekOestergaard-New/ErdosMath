import Submission.Close.Outer.Extend

/-! The suffix scan materializes no list of jobs. It decodes each
counter as two field strings, runs the smaller table, then masks the
entries once before accumulation. -/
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

variable {X Y : Type} {C : Context X} {B : Context Y} {π : Y → X}
    {D : Charge X} {m t : X → ℕ}

variable {k : ℕ} {s : X → ℕ}
    {u : (x : X) → Ink p (m x) (t x+s x) H E}

theorem same {A : Type} [Fintype A] [Nonempty A] [DecidableEq A] {v w : (x : X) → Ax (m x) A}
    (h : Width C m) (a : Series C v) (b : Series C w) :
    Tests C (fun x => v x = w x) := by
  have e := Fintype.equivFin A
  have t := (a.pack h Fintype.card_pos e).eq (b.pack h Fintype.card_pos e)
  exact Tests.change t fun _ => Fin.ext_iff.symm.trans (Numbering.vectors e _).injective.eq_iff

theorem Access.shorter (h : Access C m (fun x => t x+s x) u) (w : Width C t) (v : Width C s)
    {a : (x : X) → Ax (s x) (Shade p)} (ha : Series C a) :
    Access C m t (fun x => (u x).narrow (a x)) := by
  intro Y B π e z hz
  have j := h e z hz
  have r := ha.pull e
  have d := e.nat w.read
  have l := same (v.pull e) (j.left.remaining d) (r.map Prod.fst)
  have q := same (v.pull e) (j.right.remaining d) (r.map Prod.snd)
  exact ⟨j.left.initial,j.right.initial,j.target.initial,
    Fast.ite l j.f (Fast.const _ 0),Fast.ite q j.g (Fast.const _ 0)⟩

theorem Service.chunk (h : Service C D k p H E m t)
    (w : Width C s) (r : Access C m (fun x => t x+s x) u)
    (j : (x : X) → Fin (batches p (s x))) (hj : NatFast C (fun x => (j x).val)) :
    Pay C D (k+1) (M := size H E m) (fun x => (u x).chunk (j x)) := by
  have a := unpack (A := Shade p) w j hj
  have q := h.start (r.shorter h.digits w a)
  refine q.map h.live h.read h.fits ?_
  intro Y B π e read Z A ρ g i hi
  have b := e.chain g
  have v := r b _ (read_dest (h.depth.pull b) i hi)
  have y := a.pull b
  have sum := (y.map Prod.fst).zip (y.map Prod.snd) (·+·)
  have good := same (w.pull b) sum (v.target.remaining (b.nat h.digits.read))
  exact Fast.ite (Tests.change good fun _ => Iff.rfl) (read g i hi) (Fast.const _ 0)

theorem Service.extend (h : Service C D k p H E m t) (w : Width C s) :
    Service C (D.repeat (fun x => batches p (s x))) (k+1+3) p H E m
      (fun x => t x+s x) := by
  refine ⟨h.live.repeat (fun _ => batches_pos _ _),h.depth,h.digits.add w,h.fits,?_⟩
  intro Y B π e r u
  let f := fun y => (r y).chunk
  have z := h.pull e
  refine (Pay.sum (u := f) (a := k+1) z.live
    ((w.pull e).capacity (Fintype.card (Shade p))) z.read
    (fun _ => batches_pos _ _) z.fits ?_).replace ?_
  · intro Z A ρ g i hi
    exact (z.pull g).chunk (w.pull (e.chain g)) (u.pull g) i hi
  · intro y i
    exact (r y).exact_chunks i

end Tables
end Close.Outer
