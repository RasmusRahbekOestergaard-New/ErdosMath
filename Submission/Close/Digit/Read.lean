import Submission.Close.Digit.Carry

/-! Compute each carry as an indexed binary digit. The sign in
the target adjustment is handled as a field subtraction. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Color Close.Outer.Tables Word3.Rank Word3.Carry Finset
namespace Digit

variable {p τ b n d : ℕ} [Fact p.Prime]

variable {X Y : Type} {C : Context X} {B : Context Y} {π : Y → X}
    {m w a : X → ℕ}

def pad (q : Carry.Pattern n) : Fin (n+1) → Bool :=
  Fin.append q (fun _ : Fin 1 => false)

theorem pad_at (q : Carry.Pattern n) (i : Fin (n+1)) :
    (pad q i).toNat = atPos q (i.val+1) := by
  by_cases h : i.val < n
  · let k : Fin n := ⟨i.val,h⟩
    have v : i = k.castAdd 1 := Fin.ext rfl
    unfold pad
    rw [v,Fin.append_left]
    simp [atPos,k,h]
  · have v : i = Fin.natAdd n (0:Fin 1) := Fin.ext (by simp; omega)
    unfold pad
    rw [v,Fin.append_right]
    simp [atPos]

def lead (q : Carry.Pattern n) : Fin (n+1) → Bool :=
  Series.resize (Nat.add_comm 1 n) (Fin.append (fun _ : Fin 1 => false) q)

theorem lead_at (q : Carry.Pattern n) (i : Fin (n+1)) :
    (lead q i).toNat = atPos q i.val := by
  unfold lead Series.resize
  cases i using Fin.cases with
  | zero =>
    have h : Fin.cast (Nat.add_comm 1 n).symm (0 : Fin (n+1)) = (0 : Fin 1).castAdd n :=
      Fin.ext rfl
    rw [h,Fin.append_left]
    rfl
  | succ i =>
    have h : Fin.cast (Nat.add_comm 1 n).symm i.succ = Fin.natAdd 1 i :=
      Fin.ext (by simp [Nat.add_comm])
    rw [h,Fin.append_right]
    simp [atPos]

theorem read_pattern (h : Width C m) (i : (x : X) → Fin (2^m x))
    (t : NatFast C (fun x => (i x).val)) :
    Series C (N := m) (fun x => (Numbering.patterns (m x)).symm (i x)) := by
  refine Series.unpack (by decide : 0 < 2) finTwoEquiv.symm h ?_
  simpa only [Numbering.patterns,Equiv.apply_symm_apply] using t

theorem read_correction (w : Width C m)
    {q : (x : X) → Carry.Pattern (m x)} (h : Series C q) (p : ℕ) [Fact p.Prime] :
    Series C (N := fun x => m x+1) (fun x => correction p (q x)) := by
  have z : Series C (N := fun _ => 1) (fun _ _ => false) := ⟨fun _ _ _ => Static.const _ _⟩
  have out : Series C (N := fun x => m x+1) (fun x => pad (q x)) := h.append z w.read
  have inp : Series C (N := fun x => m x+1) (fun x => lead (q x)) :=
    (z.append h (NatFast.const C 1)).cast (fun _ => Nat.add_comm _ _)
  apply (out.zip inp (fun i j => (Length.radix p : ZMod p)*i.toNat - j.toNat)).change
  intro x
  funext i
  simp only [correction,lead_at,pad_at]

theorem read_code (hp : Length.Wide p τ) (h : Width C m) (t : NatFast C a) :
    Series C (N := m) (fun x => encode p (m x) (a x)) := by
  constructor
  intro Y B π e i hi
  have u := Length.radix_pos hp
  have hr : 0 < Length.radix p := by omega
  have k := (h.pull e).short.of_le (fun y => (i y).isLt.le)
  apply Static.decode ZMod.val (ZMod.val_injective p)
  apply ((e.nat t).fixedDigit hi k _ hr).change
  intro y
  unfold encode
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt ((digit_lt hr (a (π y)) (i y).val).trans (show Length.radix p < p by omega))]; try rfl

end Digit
end Close.Outer
