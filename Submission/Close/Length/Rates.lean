import Submission.Close.Length.Pad

/-! Restore the original input size, paying a factor for one full
stride. The factor is independent of n. The final margins are reserved
for polylogarithms in code execution and instruction simulation. -/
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

def elapsed : ℝ := 181463611360 / 100000000000
def live : ℝ := 16231749 / 10000000

theorem time_margin : 0 ≤ elapsed ∧ elapsed < (Space.race : ℝ) := by
  norm_num [elapsed,Space.race]

theorem space_margin : 0 ≤ live ∧ live < (Space.target : ℝ) := by
  norm_num [live,Space.target]

theorem ratios (q : ℕ) : (gross q:ℝ) ≤ (keep q:ℝ)*elapsed ∧
    (space q:ℝ) ≤ (keep q:ℝ)*live := by
  unfold gross space keep elapsed live
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) q]

theorem scale (hq : 0 < q) (hk : 0 < k) {a : ℝ} (ha : 0 ≤ a)
    {z : ℕ} (hz : (z:ℝ) ≤ (keep q:ℝ)*a) (n : ℕ) :
    ((p^(depth p q k n*z) : ℕ):ℝ) ≤ (↑(p^(k*z) : ℕ) : ℝ)*((n:ℝ)+2)^a := by
  let m := (steps p q k n).pred
  have l : ((p^keep q)^k)^m < n+2 :=
    Nat.pow_pred_clog_lt_self (stride_base (Fact.out : p.Prime).one_lt hq hk) (by omega)
  have e : depth p q k n*z = k*z + (m*k)*z := by
    have i : steps p q k n = m+1 := (Nat.succ_pred_eq_of_pos (steps_pos hq hk n)).symm
    rw [depth,i]
    ring
  rw [e,pow_add,Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have y : ((m*k*z:ℕ):ℝ) ≤ ((keep q*k*m:ℕ):ℝ)*a := by
    push_cast
    calc
      _ ≤ (m:ℝ)*k*((keep q:ℝ)*a) := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = _ := by ring
  rw [← pow_mul,← pow_mul] at l
  rw [Nat.cast_pow,← Real.rpow_natCast]
  refine (Real.rpow_le_rpow_of_exponent_le h y).trans ?_
  rw [Real.rpow_natCast_mul (Nat.cast_nonneg p)]
  rw [← mul_assoc] at l
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast l.le) ha

theorem occupancy (hq : 0 < q) (hk : 0 < k) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (room p q (depth p q k n) : ℝ) ≤ (↑(p^(k*space q) : ℕ) : ℝ)*((n:ℝ)+2)^live :=
  scale hq hk space_margin.1 (ratios q).2 n

def ticks (p q k r τ n : ℕ) [Fact p.Prime] :=
  let d := depth p q k n
  2^digits τ q d * (batches p (d*spare q)*r^d)

theorem cost (hq : 0 < q) (hk : 0 < k) (hp : Wide p τ) (n : ℕ) :
    (ticks p q k (base p q) τ n : ℝ) ≤ (↑(p^(k*gross q) : ℕ) : ℝ)*((n:ℝ)+2)^elapsed :=
  (Nat.cast_le.mpr (clock hp q _)).trans (scale hq hk time_margin.1 (ratios q).1 n)

end Length
end Close.Outer
