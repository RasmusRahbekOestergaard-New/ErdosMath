import Submission.Close.Select.Bound

/-! Reads from the stored polynomial row indices, with one fixed
finite coordinate dictionary per physical letter. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Choose
open Close.Color Close.Join Close.Join.Sheet Close.Score Word3 Word3.Rank Finset
open Word3.Ram BOne.MenuCode BOne.Arrays
namespace Coordinates

variable {p d h a b : ℕ} [Fact p.Prime] {H E U W : Type}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    (B : Coordinates p h a b H E U W)
variable {X : Type} {C : Context X} {n : X → ℕ}
    {L : (x : X) → Grid (n x) H E U W}
    {u : (x : X) → Front p (n x) h a} {v : (x : X) → Back p (n x) h b}
    {z : (x : X) → Position (n x) H E}

abbrev length (h : ℕ) (n : X → ℕ) (x : X) := n x*h + 1
abbrev rows (a : ℕ) (n : X → ℕ) (x : X) := n x*a

def Loaded (C : Context X) (n : X → ℕ) (h a : ℕ)
    (u : (x : X) → Plan p (n x*h) (n x*a)) :=
  Codes C p 2 (length h n) (rows a n) u

theorem Loaded.pull {Y : Type} {D : Context Y} {π : Y → X}
    (r : Loaded C n h a u) (e : Embeds D C π) :
    Loaded D (n ∘ π) h a (fun y => u (π y)) :=
  Codes.pull r e

theorem Loaded.replace (r : Loaded C n h a u)
    (i : (x : X) → Fin (n x*a)) (hi : NatFast C (fun x => (i x).val))
    (m : (x : X) → Candidate p (n x*h)) (hm : NatFast C (fun x => serial (m x))) :
    Loaded C n h a (fun x => Function.update (u x) (i x) (m x)) :=
  Codes.update r i hi hm

theorem read_modes (a : ℕ) {r : X → ℕ} (p : NatFast C r) :
    Series C (N := n) (fun x => Choose.modes (n x) a (r x)) := by
  constructor
  intro Y D π e j hj
  apply Static.decode Fin.val Fin.val_injective
  exact (NatFast.const D a).min ((e.nat p).sub ((NatFast.const D a).mul hj))

theorem read_flat {A : Type} [AddCommGroup A] (e : A ≃+ Dig p a)
    {w : (x : X) → Dig p (n x*a)} (r : Series C w) :
    Series C (N := n) (fun x => (flatten e (n x)).symm (w x)) :=
  (Series.chunks (m := n) (d := a) r).map e.symm

theorem read_map {s : ℕ} {A : Type} [AddCommGroup A] (e : A ≃+ Dig p s)
    {v : (x : X) → Plan p (n x*h) (n x*s)}
    (w : Width C n) (r : Loaded C n h s v)
    {y : (x : X) → Dig p (n x*h)} (u : Series C y) :
    Series C (N := n) (fun x => (flatten e (n x)).symm (linear (v x) (y x))) := by
  have width := (w.right h).add (Width.const C 1)
  have zero : Series C (N := fun x => n x*h) (fun _ _ => (0 : ZMod p)) :=
    ⟨fun _ _ _ => Static.const _ _⟩
  refine read_flat e ?_
  exact (Codes.vector r width (extra u)).zip (Codes.vector r width (extra zero)) (· - ·)

theorem read_offset (w : Width C n) (r : Loaded C n h a u) :
    Series C (N := n) (fun x => B.offset (u x)) := by
  have zero : Series C (N := fun x => n x*h) (fun _ _ => (0 : ZMod p)) :=
    ⟨fun _ _ _ => Static.const _ _⟩
  exact read_flat B.front (Codes.vector r ((w.right h).add (Width.const C 1)) (extra zero))

variable [Fintype H] [Fintype E] [Fintype U] [Fintype W]

theorem read_position (zh : Series C (N := n) (fun x => (z x).1))
    (zl : Series C (N := n) (fun x => (z x).2)) :
    Series C (N := fun x => n x*h) (fun x => B.position (n x) (z x)) :=
  Series.flatten (m := n) (d := h) ((zh.pair zl).map B.pos)

theorem read_first (w : Width C n) (r : Banks C n L) (t : Loaded C n h a u) :
    Banks C n (fun x => B.first (L x) (u x)) := by
  intro Y D π e z zh zl
  have c := r e z zh zl
  have t' := t.pull e
  have y := B.read_position (z := z) zh zl
  have shift := read_map B.front (w.pull e) t' y
  have off := B.read_offset (w.pull e) t'
  have blank : Series D (N := n ∘ π) (fun _ _ => (0 : Blank p)) :=
    ⟨fun _ _ _ => Static.const _ _⟩
  refine ⟨c.a,c.b,c.leftU.zip shift (·+·),(c.rightU.zip shift (·+·)).zip off (·+·),
    (c.targetU.zip shift (·+·)).zip off (·+·),?_,?_,?_⟩
  all_goals exact blank.change (fun _ => Subsingleton.elim _ _)

theorem read_shifted (w : Width C n) (r : Banks C n L) (t : Loaded C n h a u)
    (s : Loaded C n h b v) : Banks C n (fun x => B.shifted (L x) (u x) (v x)) := by
  intro Y D π e z zh zl
  have c := r e z zh zl
  have f := B.read_first w r t e z zh zl
  have shift := read_map B.tail (w.pull e) (s.pull e) (B.read_position (z := z) zh zl)
  exact ⟨c.a,c.b,f.leftU,f.rightU,f.targetU,c.leftW.zip shift (·+·),
    c.rightW.zip shift (·+·),c.targetW.zip shift (·+·)⟩

end Coordinates
end Close.Choose
