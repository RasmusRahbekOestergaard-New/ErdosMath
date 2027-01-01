import Submission.Close.Select.Forms

/-! Recover the number of different-position matches by subtracting
two charges. The subtraction is exact even when there are no matches. -/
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
variable {D : Type} {F V : D → Type} {J l k R : ℕ}
    [Fintype H] [Fintype E] [Fintype U] [Fintype W]
    [Fintype D] [∀ i, Fintype (F i)] [∀ i, Fintype (V i)]
    [∀ i, Nonempty (F i)] [∀ i, Nonempty (V i)]
    (S : Sheet l J H E U D F V)
    {A : Type} {C : Context A} {n T q : A → ℕ}
    {L : (x : A) → Grid (n x*k) H E U W}
    {u : (x : A) → Front p (n x*k) h a} {v : (x : A) → Back p (n x*k) h b}

theorem Y_cell (Q : Forms S B.frontRule k R)
    (w : Width C n) (r : Banks C (fun x => n x*k) L)
    (t : NatFast C T) (s : Loaded C (fun x => n x*k) h a u) (z : NatFast C q) :
    Cell C (pool R (widthOf l J (Fin (a+1)) H E U (Blank p)) k n) 18 (fun x => (B.frontY (L x) (u x) S (T x) (q x) : ℤ)) := by
  have job := cellY S B.frontRule Q w (B.read_first (w.right k) r s) t
    (read_modes (n := fun x => n x*k) a z)
  exact job.replace fun x => congrArg Nat.cast (B.y_eq _ _ S _ _)

theorem E_cell (Q : Forms S B.frontRule k R)
    (w : Width C n) (r : Banks C (fun x => n x*k) L)
    (t : NatFast C T) (s : Loaded C (fun x => n x*k) h a u) (z : NatFast C q) :
    Cell C (pool R (widthOf l J (Fin (a+1)) H E U (Blank p)) k n) 18 (fun x => (B.frontX (L x) (u x) S (T x) true (q x) : ℤ)) := by
  have job := cellX S B.frontRule Q true w (B.read_first (w.right k) r s) t
    (read_modes (n := fun x => n x*k) a z)
  exact job.replace fun x => by rw [B.front_eq]; simp

theorem D_cell (Q : Forms S B.frontRule k R)
    (w : Width C n) (r : Banks C (fun x => n x*k) L)
    (t : NatFast C T) (s : Loaded C (fun x => n x*k) h a u) (z : NatFast C q) :
    Cell C (pool R (widthOf l J (Fin (a+1)) H E U (Blank p)) k n) 37 (fun x => (B.frontX (L x) (u x) S (T x) false (q x) : ℤ)) := by
  have total := cellX S B.frontRule Q false w (B.read_first (w.right k) r s) t
    (read_modes (n := fun x => n x*k) a z)
  have same := B.E_cell S Q w r t s z
  refine (Cell.minus (Q.resources w) total same).replace ?_
  intro x
  rw [B.front_eq]
  simp

theorem tail_cell (Q : Forms S B.tailRule k R)
    (w : Width C n) (r : Banks C (fun x => n x*k) L)
    (t : NatFast C T) (s : Loaded C (fun x => n x*k) h a u)
    (y : Loaded C (fun x => n x*k) h b v) (z : NatFast C q) :
    Cell C (pool R (widthOf l J (Fin (b+1)) H E U W) k n) 37 (fun x => (B.tailX (L x) (u x) (v x) S (T x) false (q x) : ℤ)) := by
  have run := B.read_shifted (w.right k) r s y
  have job (eq : Bool) := cellX S B.tailRule Q eq w run t
    (read_modes (n := fun x => n x*k) b z)
  refine (Cell.minus (Q.resources w) (job false) (job true)).replace ?_
  intro x
  rw [B.back_eq,B.back_eq]
  simp

end Coordinates
end Close.Choose
