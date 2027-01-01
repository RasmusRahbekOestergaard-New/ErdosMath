import Submission.Close.Cover.Fast

/-! Avoid a recursive partition of the list. After a grid trial
multiply the weight at each index by 1+B²·error. The sum at most
doubles. A triple missed in every grid would outgrow this bound. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Outer.Tables Word3.Rank Finset
namespace Cover
open FilterRows

variable {p n s b : ℕ} [Fact p.Prime]
    (x : Fin n → Dig p s) (r : Plan p s b) (j : ℕ)

def clear (i : Fin n) := error x r b i = 0

def covers (i j k : Fin n) := clear x r i ∧ clear x r j ∧ clear x r k

def product (w : Fin n → ℕ) (i j k : Fin n) := w i * w j * w k

theorem monotone (B : ℕ) (w : Fin n → ℕ) (i j k : Fin n)
    (e : ¬covers x r i j k) :
    B^2 * product w i j k ≤ product (scale x r b B w) i j k := by
  let u := scale x r b B w
  have le (i) : w i ≤ u i := unchanged x r b B w i
  have bad (i) (h : ¬clear x r i) : B^2*w i ≤ u i := raised_weight x r b B w h
  unfold product
  by_cases a : clear x r i
  · by_cases c : clear x r j
    · have f : ¬clear x r k := fun t => e ⟨a,c,t⟩
      rw [mul_left_comm (B^2)]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le i) (le j)) (bad k f)
    · rw [← mul_assoc (B^2),mul_left_comm (B^2)]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le i) (bad j c)) (le k)
  · rw [← mul_assoc (B^2),← mul_assoc (B^2)]
    exact Nat.mul_le_mul (Nat.mul_le_mul (bad i a) (le j)) (le k)

def potential (B t : ℕ) (w : Fin n → ℕ) (i j k : Fin n) :=
  (∑ i, w i)^3 < B^t * product w i j k

theorem done {B : ℕ} {w : Fin n → ℕ} {i j k : Fin n}
    (h : potential B 0 w i j k) : False := by
  have a (v) : w v ≤ ∑ i, w i := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ v)
  rw [potential,pow_zero,one_mul,pow_succ,pow_two] at h
  exact (not_le.mpr h) (Nat.mul_le_mul (Nat.mul_le_mul (a i) (a j)) (a k))

theorem drop {B t : ℕ} (big : 8 ≤ B) (fit : B^2 * 2^b * (n*s) ≤ p^b)
    {w : Fin n → ℕ} {i j k : Fin n} (h : potential B (t+1) w i j k)
    (e : ¬covers x (pick x b w) i j k) :
    potential B t (advance x b B w) i j k := by
  have gain : B^2 * product w i j k ≤ product (advance x b B w) i j k :=
    monotone x _ B w _ _ _ e
  unfold potential at *
  calc
    _ ≤ (2*∑ i, w i)^3 := Nat.pow_le_pow_left (grow x w fit) _
    _ = 8*(∑ i, w i)^3 := by ring
    _ < 8*(B^(t+1) * product w i j k) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ ≤ B*(B^(t+1) * product w i j k) := Nat.mul_le_mul_right _ big
    _ = B^t * (B^2 * product w i j k) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ gain

theorem fresh {B t : ℕ} (h : n < B^t) (i j k : Fin n) :
    potential B (t*3) (fun _ => 1) i j k := by
  simp only [potential,product,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    mul_one,pow_mul]
  exact Nat.pow_lt_pow_left h (by decide)

end Cover
end Close.Outer
