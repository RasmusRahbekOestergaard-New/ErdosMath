import Submission.Close.Layer.Enumerate

/-! The program derives all (position,right-high) requests from an
ordinary counter. The only extra target-dependent read is the target
color of the position. No array of output coordinates is part of the input. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Color
open Word3 Word3.Ram BOne.Arrays Close.Slices

abbrev Address (l : ℕ) (P A E : Type) := (High l P A × Ax l E) × High l P A

def numbering (A : Type) [Fintype A] (d : ℕ) := Numbering.vectors (Fintype.equivFin A) d

theorem unpack {X A : Type} [Fintype A] [Nonempty A] {C : Context X}
    {n : X → ℕ} (w : Width C n) (i : (x : X) → Fin (Fintype.card A ^ n x))
    (h : NatFast C (fun x => (i x).val)) :
    Series C (N := n) (fun x => (numbering A (n x)).symm (i x)) := by
  apply Series.unpack Fintype.card_pos (Fintype.equivFin A) w
  simpa only [numbering,Equiv.apply_symm_apply] using h

namespace Address
variable {P A E U W V : Type} {d l : ℕ}
  [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]

def point (t : Ax d (Address l P A E)) : PackedPos d l P A E :=
  (fun i => (t i).1.1,fun i => (t i).1.2)

def right (t : Ax d (Address l P A E)) : Ax d (High l P A) := fun i => (t i).2

def digit (t : Address l P A E) (u : Ax l U) (j : Fin l) : Key (P × A) E U :=
  (((((t.1.1).1 j,(t.1.1).2 j),t.1.2 j),u j),(t.2.1 j,t.2.2 j))

def receiver (draw : Key (P × A) E U → V) (L : PackedGrid d l P A E U W)
    (t : Ax d (Address l P A E)) : MatrixWord d l V :=
  fun i j => draw (digit (t i) (L.targetU (point t) i) j)

theorem decode (key : V → Key (P × A) E U) (draw : Key (P × A) E U → V)
    (h : Function.RightInverse draw key) (L : PackedGrid d l P A E U W)
    (t : Ax d (Address l P A E)) :
    rows (bundleKey key) (receiver draw L t) = (point t,L.targetU (point t)) ∧
    cols (bundleKey key) (receiver draw L t) = right t := by
  have inv (z) : key (draw z) = z := h z
  constructor
  · simp only [receiver,rows,bundleKey,inv]; rfl
  · funext i
    unfold Close.Color.cols
    simp only [receiver,bundleKey,inv]
    <;> rfl

variable [Fintype P] [Fintype A] [Fintype E] [Fintype U] [Fintype W] [Fintype V]

abbrev count (l : ℕ) (P A E : Type) [Fintype P] [Fintype A] [Fintype E] (d : ℕ) :=
  Fintype.card (Address l P A E) ^ d

def list (draw : Key (P × A) E U → V) (L : PackedGrid d l P A E U W)
    (i : Fin (count l P A E d)) :=
  receiver draw L ((numbering (Address l P A E) d).symm i)

theorem readers {X : Type} {C : Context X} {n : X → ℕ}
    {L : (x : X) → PackedGrid (n x) l P A E U W}
    (draw : Key (P × A) E U → V) (table : Ready C n L) (w : Width C n) :
    AtSeries C (fun x => count l P A E (n x)) n (fun x => list draw (L x)) := by
  intro Y D π e i hi
  have t := unpack (A := Address l P A E) (w.pull e) i hi
  have p : Coordinate D (n := n ∘ π)
      (fun y => point ((numbering (Address l P A E) _).symm (i y))) :=
    ⟨t.map (fun z => z.1.1),t.map (fun z => z.1.2)⟩
  have u := (table e _ p).frontD
  exact t.zip u (fun v a j => draw (digit v a j))

theorem cover (z : PackedPos d l P A E) (y : Ax d (High l P A)) :
    ∃ i : Fin (count l P A E d),
      point ((numbering (Address l P A E) d).symm i) = z ∧
      right ((numbering (Address l P A E) d).symm i) = y := by
  let t : Ax d (Address l P A E) := fun i => ((z.1 i,z.2 i),y i)
  refine ⟨numbering _ _ t,?_⟩
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩

end Address
end Close.Color
