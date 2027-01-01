import Submission.Close.Histogram.Binary
import Submission.Face.Histogram

/-! Both empirical distributions have the same alphabet. The
normalization tests below use the very lists in the board decoder. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Histogram
open Close.Physical Close.Physical.Nine Close.Space Finset
open Face.LogBounds Shape

inductive Part
  | col | row
  deriving DecidableEq

namespace Part
variable (e : Part) (s : Shape)

def size : ℕ := match e with
  | col => width s
  | row => 9 - width s

def denominator : ℕ := match e with
  | col => 10^10
  | row => 2^(9-width s)

def numerator (k : ℕ) : ℕ := match e with
  | col => (tilt s).getD k 0
  | row => (9-width s).choose k

def r (k : ℕ) : ℝ := (e.numerator s k : ℝ) / (e.denominator s : ℝ)
def q (k : ℕ) : ℝ := ((e.size s).choose k : ℝ) / 2^(e.size s)
def ratio (k : ℕ) := e.r s k / e.q s k

theorem denom_pos : 0 < e.denominator s := by cases e <;> cases s <;> decide

theorem small : e.size s < 10 := by cases e <;> cases s <;> decide

theorem support (k : Fin 10) : 0 < e.numerator s k.val ↔ k.val ≤ e.size s := by
  cases e <;> cases s <;> fin_cases k <;> decide

theorem total : ∑ k : Fin 10, e.numerator s k.val = e.denominator s := by
  cases e <;> cases s <;> decide

theorem nonnegative (k : ℕ) : 0 ≤ e.ratio s k := by
  unfold ratio r q
  positivity

theorem positive (k : ℕ) (h : k ≤ e.size s) : 0 < e.ratio s k := by
  have u := (e.support s ⟨k,h.trans_lt (e.small s)⟩).mpr h
  have v := e.denom_pos s
  have w := Nat.choose_pos h
  exact div_pos (div_pos (Nat.cast_pos.mpr u) (Nat.cast_pos.mpr v))
    (div_pos (Nat.cast_pos.mpr w) (by positivity))

theorem normalized :
    ∑ k ∈ range (e.size s+1), ((e.size s).choose k : ℝ) * e.ratio s k =
      2^(e.size s) := by
  have eq : ∑ k ∈ range (e.size s+1), e.numerator s k = e.denominator s := by
    rw [← e.total s,Fin.sum_univ_eq_sum_range]
    refine sum_subset (range_mono (e.small s)) ?_
    intro k hk hn
    exact Nat.eq_zero_of_not_pos fun h =>
      hn (mem_range.mpr (Nat.lt_succ_of_le
        ((e.support s ⟨k,mem_range.mp hk⟩).mp h)))
  have hd : (e.denominator s : ℝ) ≠ 0 := (Nat.cast_pos.mpr (e.denom_pos s)).ne'
  calc
    _ = ∑ k ∈ range (e.size s+1), (e.numerator s k : ℝ) *
        (2^(e.size s) / (e.denominator s : ℝ)) := by
      refine sum_congr rfl fun k hk => ?_
      have h : (((e.size s).choose k : ℕ) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hk)))).ne'
      unfold ratio q r
      field_simp
    _ = _ := by
      rw [← sum_mul,← Nat.cast_sum,eq]
      field_simp

def law (score : ℝ → ℝ → ℝ) :=
  ∑ t : Shape, ((sites t : ℝ)/10^12) *
    ∑ k : Fin 10, e.r t k.val * score (e.r t k.val) (e.q t k.val)

theorem shapes : (univ : Finset Shape) = {one,three,five,six} := by
  ext i
  cases i <;> simp

set_option maxHeartbeats 4500000 in
theorem source (f : ℝ → ℝ → ℝ) : col.law f = Face.Final.sourceLaw f := by
  unfold law
  rw [shapes]
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  norm_num [Fin.sum_univ_succ,Fin.val_succ,r,q,numerator,denominator,size,
    tilt,width,sites,Nat.choose,List.getD,Face.Final.sourceLaw,
    Face.Final.m1,Face.Final.m3,Face.Final.m5,Face.Final.m6]
  <;> ring

set_option maxHeartbeats 4500000 in
theorem rows (f : ℝ → ℝ → ℝ) : row.law f = Face.Final.rowLaw f := by
  unfold law
  rw [shapes]
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  norm_num [Fin.sum_univ_succ,Fin.val_succ,r,q,numerator,denominator,size,
    width,sites,Nat.choose,Face.Final.rowLaw,
    Face.Final.m1,Face.Final.m3,Face.Final.m5,Face.Final.m6]
  <;> ring

end Part
end Close.Histogram
