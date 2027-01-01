import Submission.Close.Layer.Combine
import Submission.Close.Slices.All

/-! Source colors are indexed by the whole input position. In particular,
they need not be coordinatewise functions or pure tensors. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Color
open Word3 Word3.Ram BOne.Arrays Close.Balance

variable {X Y P A E U W : Type}
   [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
   {C : Context X} {D : Context Y} {π : Y → X} {n : X → ℕ} {l J : ℕ}

structure Coordinate (C : Context X) {n : X → ℕ} {l : ℕ}
    (z : (x : X) → PackedPos (n x) l P A E) : Prop where
  high : Series C (N := n) (fun x => (z x).1)
  low : Series C (N := n) (fun x => (z x).2)

structure Palette (C : Context X) {n : X → ℕ} {l : ℕ}
    (L : (x : X) → PackedGrid (n x) l P A E U W)
    (z : (x : X) → PackedPos (n x) l P A E) : Prop where
  left : Fast C (fun x => (L x).a (z x))
  right : Fast C (fun x => (L x).b (z x))
  frontA : Series C (N := n) (fun x => (L x).leftU (z x))
  frontB : Series C (N := n) (fun x => (L x).rightU (z x))
  frontD : Series C (N := n) (fun x => (L x).targetU (z x))
  tailA : Series C (N := n) (fun x => (L x).leftW (z x))
  tailB : Series C (N := n) (fun x => (L x).rightW (z x))
  tailD : Series C (N := n) (fun x => (L x).targetW (z x))

def Ready (C : Context X) (n : X → ℕ) {l : ℕ}
    (L : (x : X) → PackedGrid (n x) l P A E U W) :=
  ∀ ⦃Y : Type⦄ ⦃D : Context Y⦄ ⦃π : Y → X⦄, Embeds D C π →
    ∀ z : (y : Y) → PackedPos (n (π y)) l P A E,
      Coordinate D (n := n ∘ π) z → Palette D (n := n ∘ π) (fun y => L (π y)) z

variable {L : (x : X) → PackedGrid (n x) l P A E U W}
    {z : (x : X) → PackedPos (n x) l P A E}
    {f : (x : X) → Cells (n x) l → Fin J}

theorem Ready.pull (r : Ready C n L) (e : Embeds D C π) :
    Ready D (n ∘ π) (fun y => L (π y)) :=
  fun ⦃_ _ _⦄ j => r (e.chain j)

theorem Coordinate.pull (p : Coordinate C z) (e : Embeds D C π) :
    Coordinate D (n := n ∘ π) (fun y => z (π y)) := ⟨p.high.pull e,p.low.pull e⟩

variable [Fintype P] [Fintype A] [Fintype E] [Fintype U] [Fintype W]

theorem Coordinate.restore (p : Coordinate C z) (w : Width C n) (h : Read C n f) :
    Coordinate C (n := n) (fun x => (posPerm (perm (f x)) P A E).symm (z x)) :=
  ⟨(undo w h (p.high.map Prod.fst)).pair (undo w h (p.high.map Prod.snd)),
    undo w h p.low⟩

theorem Coordinate.turn (p : Coordinate C z) (w : Width C n) (h : Read C n f) :
    Coordinate C (n := n) (fun x => posPerm (perm (f x)) P A E (z x)) :=
  ⟨(rearrange w h (p.high.map Prod.fst)).pair (rearrange w h (p.high.map Prod.snd)),
    rearrange w h p.low⟩

theorem Ready.rotate (r : Ready C n L) (w : Width C n) (h : Read C n f) :
    Ready C n (fun x => rotated (perm (f x)) (L x)) := by
  intro Y D π e u hu
  have w' := w.pull e
  have h' := h.pull e
  have a := r e _ (hu.restore w' h')
  exact ⟨a.left,a.right,
    rearrange w' h' a.frontA,rearrange w' h' a.frontB,rearrange w' h' a.frontD,
    rearrange w' h' a.tailA,rearrange w' h' a.tailB,rearrange w' h' a.tailD⟩

end Close.Color
