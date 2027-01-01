import Submission.Close.Outer.Exact

/-! Widths per packed coordinate. Use the product q of the number
of copies and the number of physical letters, and d = m*k variable
packed coordinates. All rates here are integer powers. -/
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

def full (q : ℕ) := 1000000000000000000*q
def high (q : ℕ) := 623173166063000000*q
def low (q : ℕ) := 376826833937000000*q
def keep (q : ℕ) := 999999999996000000*q
def spare (q : ℕ) := 4000000*q
def margin (q : ℕ) := 1000000*q
def space (q : ℕ) := 1623174800000000000*q
def time (q : ℕ) := 1814636113500000000*q
def gross (q : ℕ) := 1814636113509000000*q
def level (q d : ℕ) := d*low q+d*spare q
def digits (τ q d : ℕ) := d*(full q*τ)
def bucket (p q d : ℕ) := p^(d*margin q)
def room (p q d : ℕ) := p^(d*space q)
def base (p q : ℕ) := p^(time q)
def rounds : ℕ := 2000000000000

structure Wide (p τ : ℕ) : Prop where
  size : 1 ≤ τ
  log : 10000000000000000*τ ≤ p.log2

structure Format (p q : ℕ) (H E : Type)
    [AddCommGroup H] [AddCommGroup E] [Fintype H] [Fintype E] where
  large : 0 < q
  site : H × E ≃+ Dig p (full q)
  hcard : Fintype.card H = p^high q
  ecard : Fintype.card E = p^low q


variable {p q d τ k r : ℕ} [Fact p.Prime]

theorem sizes (q : ℕ) : high q + low q = full q ∧ keep q + spare q = full q ∧
    spare q = 4*margin q ∧ full q ≤ space q ∧ space q ≤ time q := by
  unfold high low full keep spare margin space time
  omega

theorem posWide (h : Wide p τ) : 10000000000000000 ≤ p.log2 := by
  have u := h.size
  have v := h.log
  omega

theorem positive (hq : 0 < q) : 0 < keep q ∧ 0 < margin q ∧ 0 < full q := by
  unfold keep margin full
  omega

theorem two (hp : Wide p τ) : 16 ≤ p := by
  have h := posWide hp
  have e := (Nat.le_log2 (Fact.out : p.Prime).pos.ne').mp (show 4 ≤ p.log2 by omega)
  exact e

theorem bits (hp : Wide p τ) (q d : ℕ) :
    2^(digits τ q d) ≤ bucket p q d := by
  have h : 2^(10000000000000000*τ) ≤ p :=
    (Nat.le_log2 (Fact.out : p.Prime).pos.ne').mp hp.log
  rw [bucket]
  refine le_trans ?_ (Nat.pow_le_pow_left h (d * margin q))
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  simp only [digits,full,margin]
  calc
    _ = 1000000000000000000*(d*q*τ) := by ring
    _ ≤ 10000000000000000000000*(d*q*τ) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem stage (hp : Wide p τ) (q d : ℕ) :
    2^(level q d) ≤ bucket p q d ∧ digits τ q d + 1 ≤ bucket p q d := by
  have m : level q d ≤ digits τ q d := by
    rw [level,digits,← mul_add]
    apply Nat.mul_le_mul_left
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ hp.size)
    unfold low spare full
    omega
  exact ⟨(Nat.pow_le_pow_right (by decide : 0 < 2) m).trans (bits hp q d),
    (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (bits hp q d)⟩

theorem stage_fits (hp : Wide p τ) (q d : ℕ) : level q d ≤ room p q d := by
  have h : margin q ≤ space q := by unfold margin space; omega
  exact ((show level q d < 2^(level q d) from Nat.lt_two_pow_self).le.trans (stage hp q d).1).trans
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul_left _ h))

theorem split (p q d : ℕ) :
    p^(d * keep q) * bucket p q d ^ 4 = p^(d * full q) := by
  rw [bucket,← pow_mul,← pow_add,← (sizes q).2.1,(sizes q).2.2.1]
  congr 1
  ring

theorem bigger (p q d : ℕ) (hp : 1 < p) (hq : 0 < q) (hd : 0 < d) :
    1 < bucket p q d :=
  one_lt_pow₀ hp (Nat.mul_pos hd (positive hq).2.1).ne'

end Length
end Close.Outer
