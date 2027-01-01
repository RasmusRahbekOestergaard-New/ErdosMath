import Submission.Close.Length.Engine

/-! The padded depth is the ceiling logarithm in a slightly smaller
base, rounded to the fixed stride of the integer decomposition. No
program depends on the input length after choosing this base. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Color Close.Outer.Tables Word3.Rank Finset
namespace Length

variable {p q d τ k r : ℕ} [Fact p.Prime]

variable {H E : Type} [AddCommGroup H] [AddCommGroup E] [Fintype H] [Fintype E]

def steps (p q k n : ℕ) := Nat.clog ((p^keep q)^k) (n+2)
def depth (p q k n : ℕ) := steps p q k n*k
/-- Congruence 1 modulo 3 lets all three roles use exactly the same shift. -/
def radix (p : ℕ) := 3*(p/8)+1

theorem stride_base (hp : 1 < p) (hq : 0 < q) (hk : 0 < k) :
    1 < (p^keep q)^k :=
  one_lt_pow₀ (one_lt_pow₀ hp (positive hq).1.ne') hk.ne'

theorem steps_pos (hq : 0 < q) (hk : 0 < k) (n : ℕ) :
    0 < steps p q k n :=
  Nat.clog_pos (stride_base (Fact.out : p.Prime).one_lt hq hk) (by omega)

theorem depth_pos (hq : 0 < q) (hk : 0 < k) (n : ℕ) :
    0 < depth p q k n :=
  Nat.mul_pos (steps_pos hq hk n) hk

theorem ceiling (hq : 0 < q) (hk : 0 < k) (n : ℕ) : n+2 ≤ p^(depth p q k n * keep q) := by
  rw [depth,mul_comm _ (keep q),mul_comm (steps p q k n) k,← mul_assoc,pow_mul,pow_mul]
  exact Nat.le_pow_clog (stride_base (Fact.out : p.Prime).one_lt hq hk) _

theorem cells (hq : 0 < q) (hk : 0 < k) (n : ℕ) :
    (n+2)*bucket p q (depth p q k n)^4 ≤ p^(depth p q k n*full q) :=
  (Nat.mul_le_mul_right _ (ceiling hq hk n)).trans_eq (split p q _)

theorem input_le (hq : 0 < q) (hk : 0 < k) (n : ℕ) :
    n+2 ≤ room p q (depth p q k n) :=
  (ceiling hq hk n).trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (Nat.mul_le_mul_left _ (by unfold keep space; omega)))

theorem radix_pos (hp : Wide p τ) : 2 ≤ radix p ∧ 4 ≤ p ∧ p ≤ 4*radix p ∧ 2*radix p < p := by
  have h := two hp
  unfold radix
  omega

theorem span_le (hp : Wide p τ) (q d : ℕ) : p^(d*keep q) ≤ radix p ^ (d*full q) := by
  have f : 2^(d*full q) ≤ bucket p q d :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show d*full q ≤ digits τ q d from
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hp.size))).trans (bits hp q d)
  have z : 4^(d*full q) ≤ bucket p q d ^ 4 := by
    have a := Nat.pow_le_pow_left f 2
    rw [← pow_mul,mul_comm _ 2,pow_mul] at a
    exact a.trans (Nat.pow_le_pow_right (pow_pos (Fact.out : p.Prime).pos _) (by decide))
  have t := Nat.pow_le_pow_left (radix_pos hp).2.2.1 (d*full q)
  rw [mul_pow,← split p q d] at t
  apply le_of_mul_le_mul_left _ (show 0 < 4^(d*full q) by positivity)
  rw [mul_comm _ (p ^ _)]
  exact (Nat.mul_le_mul_left _ z).trans t

theorem enough (hp : Wide p τ) (hq : 0 < q) (hk : 0 < k) (n : ℕ) :
    n+2 ≤ radix p ^ (depth p q k n * full q) :=
  (ceiling hq hk n).trans (span_le hp q _)

theorem values (hp : Wide p τ) (hq : 0 < q) (hk : 0 < k) (n : ℕ) :
    (n+2)^τ < radix p ^ (digits τ q (depth p q k n)+1) := by
  have a := Nat.pow_le_pow_left (enough hp hq hk n) τ
  rw [← pow_mul,mul_assoc] at a
  exact lt_of_le_of_lt a (pow_lt_pow_right₀ (radix_pos hp).1 (Nat.lt_succ_self _))

variable {X : Type} {C : Context X} {n : X → ℕ}

theorem read_steps (hq : 0 < q) (hk : 0 < k) (h : NatFast C n) :
    Width C (fun x => steps p q k (n x)) :=
  Width.clog (h.add (NatFast.const C 2)) (stride_base (Fact.out : p.Prime).one_lt hq hk)

theorem read_depth (hq : 0 < q) (hk : 0 < k) (h : NatFast C n) :
    Width C (fun x => depth p q k (n x)) :=
  (read_steps hq hk h).right k

end Length
end Close.Outer
