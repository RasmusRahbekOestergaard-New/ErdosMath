import Submission.Close.Space.Capacity

/-! Account for the read-only input, program operands, fixed scratch
registers, the accumulator, the trie and its construction space. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Space
open Close.Physical Close.Physical.Nine Close.Color Close.Join Close.Join.Sheet
open Finset

def scale (v R c : ℕ) := c+23+8+20*R+1 + (v+1)*(2+12*v)

theorem envelope {d n t : ℕ} (v R c : ℕ) (h : d ≤ n.log2) (a : n ≤ t) :
    c + 8*n + (20*R*t + poly v d t) ≤ Launch.envelope (scale v R c) 2 n t := by
  let L := n.log2+2
  let C := c+23+8+20*R+1
  have l : 1 ≤ L := by unfold L; omega
  have dl : d ≤ L := by unfold L; omega
  have p : v*d+1 ≤ (v+1)*L := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ dl) l
  have q : 2+12*(v*d) ≤ (2+12*v)*L := by
    rw [add_mul,mul_assoc]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ l)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ dl))
  have small : c + 8*n + (20*R*t + (23+t)) ≤ C*(t+1) := by
    have u := Nat.mul_le_mul_left 8 a
    unfold C
    rw [Nat.mul_add,Nat.mul_one]
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have init := small.trans (Nat.le_mul_of_pos_right _ (show 1 ≤ L^2 from Nat.one_le_pow _ _ l))
  have tail := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.le_succ t) p) q
  unfold poly
  calc
    _ = (c + 8*n + (20*R*t + (23+t))) + t*(v*d+1)*(2+12*(v*d)) := by omega
    _ ≤ C*(t+1)*L^2 + (t+1)*((v+1)*L)*((2+12*v)*L) := Nat.add_le_add init tail
    _ = _ := by unfold Launch.envelope scale C L; ring

variable {P A E U W : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype P] [Fintype A] [Fintype E] [Fintype U] [Fintype W]
    {l k u r : ℕ} {D : Type} [Fintype D] (F : D → Type) [∀ t, Fintype (F t)]

theorem volume (l d : ℕ) :
    Color.volume l d P A E = positions P A E ^ (l*d) := by
  rw [Color.volume,site_size,pow_mul]

theorem depth_le (x : Sample l k u P A E U W)
    (base : 1 < Fintype.card (Color.Site l P A E)^k) : x.m*k ≤ x.size.log2 := by
  have h : 2 ≤ Fintype.card (Color.Site l P A E) := by
    by_contra h
    have a : Fintype.card (Color.Site l P A E) ≤ 1 := by omega
    have b := Nat.pow_le_pow_left a k
    rw [one_pow] at b
    exact (not_le.mpr base) b
  have pos : 0 < x.size := pow_pos Fintype.card_pos _
  exact (Nat.le_log2 pos.ne').mpr (Nat.pow_le_pow_left h _)

def fixed (p : Launch.Binary) := 3*p.code.length + 1 + p.offset

theorem words (x : Sample l k u P A E U W) (p : Launch.Binary) (R : ℕ)
    (base : 1 < Fintype.card (Color.Site l P A E)^k)
    (h : Fintype.card P * Fintype.card A ≤ r)
    (e : Fintype.card U * Fintype.card W ≤ r) (f : ∀ t, Fintype.card (F t) ≤ r) :
    p.space x.words (Marking.storage l P A E U W (Strips l F) R k x.m) ≤
      Launch.envelope (scale (slope P A E U W F l) R (fixed p)) 2 x.size
        (peak P A E l r (x.m*k)) := by
  have side : 0 < r := lt_of_lt_of_le (Nat.mul_pos Fintype.card_pos Fintype.card_pos) h
  have a : x.size ≤ peak P A E l r (x.m*k) := by
    rw [Sample.size,volume,peak]
    exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ side) _
  apply le_trans _ (envelope _ _ _ (depth_le x base) a)
  have z := storage P A E U W F h e f l k x.m R
  rw [Launch.Binary.space,Launch.Binary.base,x.length,fixed]
  omega

end Close.Space
