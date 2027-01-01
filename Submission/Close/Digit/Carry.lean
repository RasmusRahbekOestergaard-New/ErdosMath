import Submission.Close.Length.Pad
import Submission.Word3.Carry

/-! A common adjustment of the target vector for each internal carry
string. The low- and high-end carries are zero. The proof works with
unshifted nonnegative keys, including empty and singleton arrays. -/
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

def encode (p n x : ℕ) : Dig p n :=
  fun i => digit (Length.radix p) x i.val

def correction (p : ℕ) (q : Carry.Pattern n) : Dig p (n+1) :=
  fun i => (Length.radix p:ZMod p)*(atPos q (i.val+1):ZMod p) - atPos q i.val

theorem cast {z : ℤ} (h : z.natAbs < p) : (z:ZMod p) = 0 ↔ z = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun e => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e (by simpa using h),
    fun e => by simp [e]⟩

theorem carry_at (hp : Length.Wide p τ) (x y z : ℕ) (q : Carry.Pattern n) (i : Fin (n+1)) :
    encode p (n+1) x i + encode p (n+1) y i = encode p (n+1) z i + correction p q i ↔
      delta (Length.radix p) x y z q i.val = 0 := by
  have v := Length.radix_pos hp
  have h : (delta (Length.radix p) x y z q i.val).natAbs < p :=
    (delta_bound (by omega : 0 < Length.radix p) x y z q i.val).trans_lt (by omega)
  rw [← cast h,← sub_eq_zero]
  apply iff_of_eq
  congr 1
  simp only [Carry.delta,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,encode,correction]
  abel

theorem match_iff (hp : Length.Wide p τ) {x y z : ℕ} (q : Carry.Pattern n)
    (hx : x < Length.radix p ^ (n+1)) (hy : y < Length.radix p ^ (n+1))
    (hz : z < Length.radix p ^ (n+1)) :
    encode p (n+1) x + encode p (n+1) y = encode p (n+1) z + correction p q ↔
      x+y=z ∧ q = pattern n (Length.radix p) x y := by
  have hr : 0 < Length.radix p := lt_of_lt_of_le (by decide : 0 < 2) (Length.radix_pos hp).1
  rw [← exact_iff hr hx hy hz (q := q)]
  constructor
  · intro h i hi
    exact (carry_at hp x y z q ⟨i,Nat.lt_succ_of_le hi⟩).mp (congrFun h _)
  · intro h
    exact funext fun i => (carry_at hp x y z q i).mpr (h i.val (Nat.le_of_lt_succ i.isLt))

theorem injective (hp : Length.Wide p τ) {x y : ℕ}
    (hx : x < Length.radix p ^ (n+1)) (hy : y < Length.radix p ^ (n+1)) :
    encode p (n+1) x = encode p (n+1) y → x = y := by
  intro h
  let q := pattern n (Length.radix p) y 0
  have h0 : 0 < Length.radix p ^ (n+1) := lt_of_le_of_lt (Nat.zero_le x) hx
  have m := (match_iff hp q hy h0 hy).mpr ⟨Nat.add_zero _,rfl⟩
  exact (Nat.add_zero x).symm.trans ((match_iff hp q hx h0 hy).mp (by rw [h]; exact m)).1

theorem sum_patterns (hp : Length.Wide p τ) {x y z : ℕ}
    (hx : x < Length.radix p ^ (n+1)) (hy : y < Length.radix p ^ (n+1))
    (hz : z < Length.radix p ^ (n+1)) (w : ℤ) :
    ∑ q : Carry.Pattern n, (if encode p (n+1) x + encode p (n+1) y =
        encode p (n+1) z + correction p q then w else 0) =
      if x+y=z then w else 0 := by
  simp_rw [fun q => match_iff hp q hx hy hz]
  by_cases h : x+y=z <;> simp [h]

end Digit
end Close.Outer
