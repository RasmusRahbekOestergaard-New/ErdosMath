import Submission.Close.Space.Words

/-! All dimensions are natural numbers. The lower bound on bit length
here is only for space. It does not impose an upper bound on the field
chosen to absorb the much tighter time losses. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Space
open Close.Physical Close.Physical.Nine Close.Color Close.Join Close.Join.Sheet
open Finset
open Close.Tensor.Transform

abbrev anchor (p a : ℕ) := Digits p (362954062000000000*a)
abbrev inner (p a : ℕ) := Digits p (260219104063000000*a)
abbrev low (p a : ℕ) := Digits p (376826833937000000*a)
abbrev front (p a : ℕ) := Digits p (247186875806000000*a)
abbrev tail (p a : ℕ) := Digits p (129639958131000000*a)

def radix (p a : ℕ) := p^(1000000000000000000*a)
def limit (p a : ℕ) := p^(623174696277073103*a)
def multiplicity (p a : ℕ) := 1000000*a*Nat.clog 2 p
def exponent : ℝ := 1623174696277073103 / 1000000000000000000
def target : ℚ := 64927 / 40000

theorem strict : 0 ≤ exponent ∧ exponent < (target : ℝ) ∧ (0 : ℚ) < target := by
  norm_num [exponent,target]

variable {p a : ℕ} [NeZero p]

theorem high_dim (hp : 1 < p) :
    Fintype.card (anchor p a) * Fintype.card (inner p a) ≤ limit p a := by
  simp only [anchor,inner,Digits,Fintype.card_fun,Fintype.card_fin,ZMod.card,limit,← pow_add]
  exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt hp) (by omega)

theorem colors_dim (hp : 1 < p) :
    Fintype.card (front p a) * Fintype.card (tail p a) ≤ limit p a := by
  simp only [front,tail,Digits,Fintype.card_fun,Fintype.card_fin,ZMod.card,limit,← pow_add]
  exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt hp) (by omega)

theorem sites_dim (p a : ℕ) [NeZero p] :
    positions (anchor p a) (inner p a) (low p a) = radix p a := by
  simp only [positions,anchor,inner,low,Digits,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,radix,← pow_add]
  congr 1
  omega

theorem ceil_bound (hp : 1 < p) : 2^Nat.clog 2 p ≤ 2*p := by
  have pos := Nat.clog_pos (by decide : 1 < 2) hp
  have low := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hp
  exact (show 2^Nat.clog 2 p = 2*2^(Nat.clog 2 p).pred by
    rw [← pow_succ',show (Nat.clog 2 p).pred+1 = Nat.clog 2 p from Nat.succ_pred_eq_of_pos pos]).le.trans (Nat.mul_le_mul_left _ low.le)

theorem binary (hp : 1 < p) (big : 1000000 ≤ p.log2) :
    2^(623174073103 * multiplicity p a) ≤ limit p a := by
  have h : (2^Nat.clog 2 p)^1000000 ≤ p^1000001 := by
    apply le_trans (Nat.pow_le_pow_left (ceil_bound hp) _)
    rw [mul_pow]
    have ht : (2 : ℕ)^1000000 ≤ p := (Nat.le_log2 (Nat.zero_lt_of_lt hp).ne').mp big
    exact (Nat.mul_le_mul_right (p^1000000) ht).trans_eq (pow_succ' p 1000000).symm
  calc
    _ = ((2^Nat.clog 2 p)^1000000)^(623174073103*a) := by
      rw [← pow_mul,← pow_mul]
      unfold multiplicity
      congr 1
      ring
    _ ≤ (p^1000001)^(623174073103*a) := Nat.pow_le_pow_left h _
    _ = _ := by
      rw [← pow_mul,limit]
      congr 1
      omega

theorem power (p a l d : ℕ) [NeZero p] :
    (peak (anchor p a) (inner p a) (low p a) l (limit p a) d : ℝ) =
      (Color.volume l d (anchor p a) (inner p a) (low p a) : ℝ)^exponent := by
  rw [peak,volume,sites_dim,radix,limit,← pow_add,← pow_mul,← pow_mul]
  simp only [Nat.cast_pow]
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p),← Real.rpow_natCast]
  congr 1
  unfold exponent
  push_cast
  ring

end Close.Space
