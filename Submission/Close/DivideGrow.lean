import Submission.Close.Registers

/-! Long division using a restartable doubling scan. There is no stack of powers
and the program does not read the number of bits in a word.

0 = one, 1 = zero, 2 = array base, 3,4 = original operands, 5 = result.
7 = positive divisor, 8 = residual + 1, 9 = accumulated quotient,
10 = outer guard, 11,12 = doubled divisor and its multiplier,
13 = inner guard. All registers are ordinary cells of the official RAM.
-/

namespace Close.Divide
open Boost Boost.RAM

def check : Cmd := .bin .plus 13 11 11 ;;ₘ .bin .minus 13 13 8

def doubleStep : Cmd :=
  .bin .plus 11 11 11 ;;ₘ .bin .plus 12 12 12 ;;ₘ check

def grow : Cmd := .loop 13 doubleStep

def seed : Cmd := .mov 11 7 ;;ₘ .mov 12 0 ;;ₘ check

def pick : Cmd := seed ;;ₘ grow

variable {B H w : ℕ} {s : State} {d p y R : ℤ}

/-- R is one greater than the ordinary remainder. The test 2d - R < 0
is precisely the test for whether another doubling will fit. -/
structure Scan (s : State) (d p R : ℤ) : Prop where
  rem : s.reg 8 = R
  val : s.reg 11 = d
  mul : s.reg 12 = p
  flag : s.reg 13 = d + d - R

theorem check_run (H : ℕ) (space : 2 * w + 2 ≤ B) (hd : 0 < d)
    (hR : R ≤ (w : ℤ) + 1) (fit : d < R)
    (h8 : s.reg 8 = R) (h11 : s.reg 11 = d) (h12 : s.reg 12 = p) :
    ∃ t, Trace B H check s t 2 ∧ Keeps 13 s t ∧ Scan t d p R := by
  have a := Trace.calcOp (B := B) (H := H) s .plus 13 11 11 (d+d)
    (by simp [Arith.eval, h11]) (by omega)
  have b := Trace.calcOp (B := B) (H := H) (s.put 13 (d+d)) .minus 13 13 8 (d+d-R)
    (by simp [Arith.eval, State.put, h8]) (by omega)
  refine ⟨_, a.seq b, (Keeps.put s 13 _ le_rfl).extend le_rfl, ?_⟩
  constructor <;> simp [State.put, h8, h11, h12]

theorem double_run (H : ℕ) (space : 2 * w + 2 ≤ B)
    (hd : 0 < d) (hp : 0 < p) (small : p ≤ d)
    (hR : R ≤ (w : ℤ) + 1) (fit : d + d < R) (st : Scan s d p R) :
    ∃ t, Trace B H doubleStep s t 4 ∧ Keeps 11 s t ∧ Scan t (d+d) (p+p) R := by
  have a := Trace.calcOp (B := B) (H := H) s .plus 11 11 11 (d+d)
    (by simp [Arith.eval, st.val]) (by omega)
  have b := Trace.calcOp (B := B) (H := H) (s.put 11 (d+d)) .plus 12 12 12 (p+p)
    (by simp [State.put, Arith.eval, st.mul]) (by omega)
  let u := (s.put 11 (d+d)).put 12 (p+p)
  obtain ⟨t, c, hk, hs⟩ := check_run (s := u) (p := p+p) H space
    (by omega : 0 < d+d) hR fit (by simp [u, State.put, st.rem]) rfl rfl
  have hu : Keeps 11 s u := (Keeps.put s 11 _ le_rfl).extend (by decide)
  exact ⟨t, a.seq (b.seq c), hu.trans (hk.restrict (by decide)), hs⟩

theorem grow_run (H : ℕ) (space : 2 * w + 2 ≤ B)
    (hy : 0 < y) (hR : R ≤ (w : ℤ) + 1) (f : ℕ)
    (hd : 0 < d) (hp : 0 < p) (paid : d = y * p)
    (fit : d < R) (fuel : R ≤ d * 2^f) (st : Scan s d p R) :
    ∃ t D P, Trace B H grow s t (6*f+2) ∧ Keeps 11 s t ∧ Scan t D P R ∧
      D = y * P ∧ 0 < P ∧ P ≤ D ∧ D < R ∧ R ≤ D+D := by
  induction f generalizing s d p with
  | zero =>
    simp only [pow_zero, mul_one] at fuel
    omega
  | succ f ih =>
    have small : p ≤ d := by
      rw [paid]
      simpa using (mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ y by omega) hp.le)
    have hb : (s.reg 13).natAbs ≤ B := by rw [st.flag]; omega
    by_cases hnxt : d+d < R
    · obtain ⟨v, step, keep, sv⟩ := double_run H space hd hp small hR hnxt st
      have rest : R ≤ (d+d) * 2^f := by
        rw [pow_succ] at fuel
        linarith only [fuel]
      have hm : d+d = y * (p+p) := by rw [mul_add, ← paid]
      obtain ⟨t, D, P, run, kt, post⟩ := ih (s := v) (d := d+d) (p := p+p)
        (by omega) (by omega) hm hnxt rest sv
      have hneg : s.reg 13 < 0 := by rw [st.flag]; omega
      exact ⟨t, D, P, (Trace.more 13 hb hneg step run).mono (by omega), keep.trans kt, post⟩
    · have hn : ¬ s.reg 13 < 0 := by rw [st.flag]; omega
      exact ⟨s, d, p, (Trace.stop s 13 doubleStep hb hn).mono (by omega),
        .refl _ _, st, paid, hp, small, fit, by omega⟩

theorem pick_run (H : ℕ) (space : 2 * w + 2 ≤ B)
    (hy : 0 < y) (hR : R ≤ (w : ℤ) + 1) (f : ℕ)
    (fit : y < R) (fuel : (w : ℤ) < 2^f)
    (h0 : s.reg 0 = 1) (h7 : s.reg 7 = y) (h8 : s.reg 8 = R) :
    ∃ t D P, Trace B H pick s t (6*f+6) ∧ Keeps 11 s t ∧ Scan t D P R ∧
      D = y * P ∧ 0 < P ∧ P ≤ D ∧ D < R ∧ R ≤ D+D := by
  have a := Trace.copyReg (B := B) (H := H) s 11 7 y h7 (by omega)
  have b := Trace.copyReg (B := B) (H := H) (s.put 11 y) 12 0 1
    (by simp [State.put, h0]) (by omega)
  let u := (s.put 11 y).put 12 1
  obtain ⟨v, c, kc, sc⟩ := check_run (s := u) (p := 1) H space hy hR fit
    (by simp [u, State.put, h8]) rfl rfl
  have hv : Keeps 11 s u := (Keeps.put s 11 _ le_rfl).extend (by decide)
  have hle : R ≤ y * 2^f := by
    have h : (1 : ℤ) * 2^f ≤ y * 2^f :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [one_mul] at h
    omega
  obtain ⟨t, D, P, run, kt, post⟩ := grow_run H space hy hR f hy
    (by decide : (0 : ℤ) < 1) (by simp) fit hle sc
  exact ⟨t, D, P, ((a.seq (b.seq c)).seq run).mono (by omega),
    (hv.trans (kc.restrict (by decide))).trans kt, post⟩

end Close.Divide
