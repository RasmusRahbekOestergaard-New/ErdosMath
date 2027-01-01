import Submission.Close.Layer.Split

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Color.Layout
open Word3 Word3.Ram BOne.Arrays Close.Slices

def bank (l : ℕ) (P A E U W : Type) [Fintype P] [Fintype A] [Fintype E]
    [Fintype U] [Fintype W] :=
  max (Fintype.card (Source l P A E U W)) (Fintype.card (Address l P A E))

def memory (R B k m : ℕ) := 20*R*B^(m*k)
def operations (l J k R m : ℕ) := 8*(J^(k*l)*R)^m

variable {P A E U W V G O : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [AddCommGroup G] [Fintype G] [Fintype V] [Fintype P] [Fintype A]
    [Fintype E] [Fintype U] [Fintype W]
    {X : Type} {C : Context X}
    {n a s q : X → ℕ} {l J b R k : ℕ} (S : Layout P A E U V G O)
    (hj : 0 < J) (pos : 0 < b) (g : ℕ)
    {Q : S.Bundled l J g b k W R}

theorem bank_pos (l : ℕ) : 0 < bank l P A E U W :=
  lt_of_lt_of_le (Fintype.card_pos (α := Address l P A E)) (le_max_right _ _)

def mixedTable (S : Layout P A E U V G O) (J g : ℕ)
    (draw : Key (P × A) E U → V) {d : ℕ} (L : PackedGrid d l P A E U W)
    (t : Fin (Address.count l P A E d)) :=
  S.combined J g L (Address.list draw L t)

include hj in
theorem split_job (valid : S.Valid g pos Q) (hr : 1 < R)
    {L : (x : X) → PackedGrid (n x*k) l P A E U W}
    (draw : Key (P × A) E U → V) (i : Width C a) (j : Width C s)
    (eq : ∀ x, a x+s x = n x)
    (lo : ∀ x, (bank l P A E U W)^(n x*k) ≤ R^s x)
    (hi : ∀ x, R^s x ≤ R*(bank l P A E U W)^(n x*k))
    (table : Ready C (fun x => n x*k) L) :
    Paid C (fun x => memory R (bank l P A E U W) k (n x))
      (fun x => operations l J k R (n x))
      (M := fun x => Address.count l P A E (n x*k))
      (fun x => S.mixedTable J g draw (L x)) := by
  have e : n = fun x => a x+s x := funext fun x => (eq x).symm
  subst n
  let len := fun x => Address.count l P A E (depth a s k x)
  have w : Width C (depth a s k) := (i.add j).right k
  have m : NatFast C len := w.capacity _
  have room (x : X) : Fintype.card (Source l P A E U W) ^ depth a s k x ≤ R^s x :=
    (Nat.pow_le_pow_left (le_max_left _ _) _).trans (lo x)
  have small (x : X) : len x ≤ R^s x :=
    (Nat.pow_le_pow_left (le_max_right _ _) _).trans (lo x)
  have h := S.all_layers hj pos g valid (Nat.zero_lt_of_lt hr) m i j table
    (Address.readers draw table w) room
  refine h.enlarge ?_ ?_
  · intro x
    apply (scratch_bound s len x (small x)).trans
    rw [memory,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (hi x)
  · intro x
    apply (cycles_bound a s len x l k (by omega : 0 < R) hj (small x)).trans
    rw [Nat.mul_assoc,main_count (n := fun y => a y+s y) l J k R x rfl]
    exact le_rfl

include hj in
theorem engine (valid : S.Valid g pos Q) (hr : 1 < R) (hb : bank l P A E U W ^ k ≤ R)
    {L : (x : X) → PackedGrid (n x*k) l P A E U W}
    (draw : Key (P × A) E U → V) (w : Width C n)
    (table : Ready C (fun x => n x*k) L) :
    Paid C (fun x => memory R (bank l P A E U W) k (n x))
      (fun x => operations l J k R (n x))
      (M := fun x => Address.count l P A E (n x*k))
      (fun x => S.mixedTable J g draw (L x)) := by
  obtain ⟨i,j⟩ := split_width w hr (bank l P A E U W) k
  exact S.split_job hj pos g valid hr draw i j (fun _ => first_suffix hb _)
    (fun _ => fits hr _ _ _) (fun _ => overhead hr (bank_pos l) _ _) table

end Close.Color.Layout
