import Submission.Close.Digit.Read

/-! Use one grid for all three roles. In radix 1 modulo 3 the
all-maximal-digit word is divisible by 3. Its digitwise complement
converts the third summand to an ordinary two-source target. -/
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

theorem cut {x y b k : ℕ} (hb : 0 < b) (h : x+y+1 = b*k) :
    x/b + y/b + 1 = k := by
  have a := Nat.mod_add_div x b
  have c := Nat.mod_add_div y b
  have u := Nat.mod_lt x hb
  have v := Nat.mod_lt y hb
  have t : x/b + y/b < k := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le b)
    rw [Nat.mul_add]
    omega
  have e : k < x/b + y/b + 2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le b)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_two]
    omega
  omega

theorem digit_complement {x y i : ℕ} (hb : 0 < b) (h : x+y+1=b^n) (hi : i < n) :
    digit b x i + digit b y i + 1 = b := by
  have f (j : ℕ) (hj : j ≤ n) :
      x/b^j + y/b^j + 1 = b^(n-j) :=
    cut (pow_pos hb _) (h.trans (by rw [← pow_add,Nat.add_sub_of_le hj]))
  have a := f i hi.le
  have c := congrArg (b * ·) (f (i+1) hi)
  rw [← pow_succ',show n-(i+1)+1=n-i by omega,Nat.mul_add,Nat.mul_add,Nat.mul_one] at c
  have l := peel b x i
  have r := peel b y i
  omega

def top (p n : ℕ) := Length.radix p ^ (n+1) - 1
def shift (p n : ℕ) := top p n / 3

theorem divisible (p k : ℕ) : Length.radix p ^ k % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ k h =>
    rw [pow_succ,Nat.mul_mod,h]
    have e : Length.radix p % 3 = 1 := by unfold Length.radix; omega
    rw [e] <;> rfl

theorem triple (p n : ℕ) : 3*shift p n = top p n := by
  have h := divisible p (n+1)
  unfold shift top
  omega

def allOnes (p n : ℕ) : Dig p n := fun _ => ((Length.radix p-1:ℕ):ZMod p)

def aim (p : ℕ) (q : Carry.Pattern n) := allOnes p (n+1) + correction p q

theorem complement (hp : Length.Wide p τ) {x : ℕ}
    (h : x ≤ top p n) :
    encode p (n+1) (top p n-x) + encode p (n+1) x = allOnes p (n+1) := by
  have hb := (Length.radix_pos hp).1
  have pos := pow_pos (show 0 < Length.radix p by omega) (n+1)
  have e : top p n-x+x+1 = Length.radix p ^ (n+1) := by unfold top at h ⊢; omega
  funext i
  have w := digit_complement (by omega : 0 < Length.radix p) e i.isLt
  change (digit (Length.radix p) (top p n-x) i.val : ZMod p) +
    (digit (Length.radix p) x i.val : ZMod p) = ((Length.radix p-1:ℕ):ZMod p)
  rw [← Nat.cast_add]
  exact congrArg (Nat.cast : ℕ → ZMod p) (by omega)

theorem three_iff (hp : Length.Wide p τ) {x y z : ℕ} (q : Carry.Pattern n)
    (hx : x ≤ top p n) (hy : y ≤ top p n) (hz : z ≤ top p n) :
    encode p (n+1) x + encode p (n+1) y + encode p (n+1) z = aim p q ↔
      x+y+z = top p n ∧ q = pattern n (Length.radix p) x y := by
  have h : top p n < Length.radix p ^ (n+1) :=
    Nat.sub_lt (pow_pos (lt_of_lt_of_le (by decide : 0 < 2) (Length.radix_pos hp).1) _) (by decide)
  rw [aim,← complement hp hz,add_right_comm _ (encode p (n+1) z) (correction p q),
    add_left_inj,match_iff hp q (hx.trans_lt h) (hy.trans_lt h) ((Nat.sub_le _ _).trans_lt h)]
  exact and_congr (by omega) Iff.rfl

end Digit
end Close.Outer
