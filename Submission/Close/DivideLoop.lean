import Submission.Close.DivideGrow

namespace Close.Divide
open Boost Boost.RAM

/-- Invariant X + 1 = R + y*q. All three terms are mathematical
integers. The program never computes y*q to test the invariant. -/
structure Acc (s : State) (X y R q : ℤ) : Prop where
  one : s.reg 0 = 1
  den : s.reg 7 = y
  rem : s.reg 8 = R
  quo : s.reg 9 = q
  flag : s.reg 10 = y - R
  paid : X + 1 = R + y * q
  positive : 0 < R
  partialQ : 0 ≤ q

def consume : Cmd :=
  .bin .minus 8 8 11 ;;ₘ .bin .plus 9 9 12 ;;ₘ .bin .minus 10 7 8

def oneRound : Cmd := pick ;;ₘ consume
def divideLoop : Cmd := .loop 10 oneRound

/-- f bounds the number of doublings in each scan, e the number of subtractions. -/
def ticks (f e : ℕ) : ℕ := (6*f+11)*e+2

variable {B H w : ℕ} {s t : State} {X y R q D P : ℤ}

theorem Acc.bounds (h : Acc s X y R q) (hy : 0 < y) : R + q ≤ X + 1 := by
  have hl : q ≤ y * q := by
    simpa using (mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ y by omega) h.partialQ)
  rw [h.paid]
  omega

theorem consume_run (H : ℕ) (space : 2*w + 2 ≤ B)
    (hx : X ≤ w) (hy : 0 < y) (hw : y ≤ w)
    (a : Acc s X y R q) (keep : Keeps 11 s t) (scan : Scan t D P R)
    (hp : D = y * P) (pos : 0 < P) (small : P ≤ D) (fit : D < R) :
    ∃ u, Trace B H consume t u 3 ∧ Keeps 8 t u ∧ Acc u X y (R - D) (q + P) := by
  have h := a.bounds hy
  have hq := a.partialQ
  have h9 := (keep.low 9 (by decide)).trans a.quo
  have h7 := (keep.low 7 (by decide)).trans a.den
  have h0 := (keep.low 0 (by decide)).trans a.one
  have p := Trace.calcOp (B := B) (H := H) t .minus 8 8 11 (R-D)
    (by simp [Arith.eval, scan.rem, scan.val]) (by omega)
  have b := Trace.calcOp (B := B) (H := H) (t.put 8 (R-D)) .plus 9 9 12 (q+P)
    (by simp [Arith.eval, State.put, h9, scan.mul]) (by omega)
  let z := (t.put 8 (R-D)).put 9 (q+P)
  have c := Trace.calcOp (B := B) (H := H) z .minus 10 7 8 (y-(R-D))
    (by simp [Arith.eval, z, State.put, h7]) (by omega)
  refine ⟨_, p.seq (b.seq c), ((Keeps.put t 8 _ le_rfl).extend (by decide)).extend (by decide), ?_⟩
  have idn : X + 1 = (R-D) + y * (q+P) := by
    rw [a.paid, mul_add, ← hp]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, idn, by omega, by omega⟩ <;> simp [z, State.put, h0, h7]

theorem loop_run (H : ℕ) (space : 2*w + 2 ≤ B) (hx : X ≤ w) (hy : 0 < y) (hw : y ≤ w)
    (f : ℕ) (wide : (w : ℤ) < 2^f) (e : ℕ)
    (fuel : R ≤ 2^e) (a : Acc s X y R q) :
    ∃ u r k, Trace B H divideLoop s u (ticks f e) ∧ Keeps 8 s u ∧
      Acc u X y r k ∧ r ≤ y := by
  induction e generalizing s R q with
  | zero =>
    rw [pow_zero] at fuel
    have hr := a.positive
    have hb : (s.reg 10).natAbs ≤ B := by rw [a.flag]; omega
    have hn : ¬ s.reg 10 < 0 := by rw [a.flag]; omega
    exact ⟨s, R, q, (Trace.stop s 10 oneRound hb hn).mono (by simp [ticks]),
      .refl _ _, a, by omega⟩
  | succ e ih =>
    have hr := a.positive
    have hq := a.partialQ
    have h := a.bounds hy
    have hR : R ≤ (w : ℤ) + 1 := by omega
    have hb : (s.reg 10).natAbs ≤ B := by rw [a.flag]; omega
    by_cases more : y < R
    · obtain ⟨t, D, P, scanRun, kt, scan, eq, pos, small, fit, done⟩ :=
        pick_run H space hy hR f more wide a.one a.den a.rem
      obtain ⟨v, step, kv, av⟩ := consume_run H space hx hy hw a kt scan eq pos small fit
      have rest : R - D ≤ 2^e := by
        rw [pow_succ] at fuel
        omega
      obtain ⟨u, r, k, ru, ku, out⟩ := ih rest av
      have hn : s.reg 10 < 0 := by rw [a.flag]; omega
      have run := Trace.more 10 hb hn (scanRun.seq step) ru
      have cost : 6*f+6 + 3 + 2 + ticks f e ≤ ticks f (e+1) := by
        simp only [ticks, Nat.mul_succ]
        omega
      exact ⟨u, r, k, run.mono cost, ((kt.restrict (by decide)).trans kv).trans ku, out⟩
    · have hn : ¬ s.reg 10 < 0 := by rw [a.flag]; omega
      exact ⟨s, R, q, (Trace.stop s 10 oneRound hb hn).mono (by unfold ticks; omega),
        .refl _ _, a, by omega⟩

/-- Normalize a signed numerator. For x < 0 divide -x-1. -/
def mag (x : ℤ) : ℤ := if x < 0 then -x-1 else x
def den (y : ℤ) : ℤ := if y < 0 then -y else y

def start : Cmd :=
  .cond 3 (.bin .minus 8 1 3) (.bin .plus 8 3 0) ;;ₘ
  .mov 9 1 ;;ₘ .bin .minus 10 7 8

theorem start_run (H : ℕ) (space : 2*w + 2 ≤ B)
    {x : ℤ} (hx : x.natAbs ≤ w) (hy : 0 < y) (hw : y ≤ w)
    (h0 : s.reg 0 = 1) (h1 : s.reg 1 = 0) (h3 : s.reg 3 = x) (h7 : s.reg 7 = y) :
    ∃ u, Trace B H start s u 5 ∧ Keeps 8 s u ∧ Acc u (mag x) y (mag x+1) 0 := by
  have ha : (s.reg 3).natAbs ≤ B := by rw [h3]; omega
  have hm : 0 ≤ mag x ∧ mag x ≤ w := by unfold mag; split <;> omega
  have init : Trace B H (.cond 3 (.bin .minus 8 1 3) (.bin .plus 8 3 0))
      s (s.put 8 (mag x+1)) 3 := by
    by_cases h : x < 0
    · exact .yes 3 _ ha (by omega) (.calcOp s .minus 8 1 3 _
        (by simp [Arith.eval, h1, h3, mag, h]) (by omega))
    · exact .no 3 _ ha (by omega) (.calcOp s .plus 8 3 0 _
        (by simp [Arith.eval, h0, h3, mag, h]) (by omega))
  have b := Trace.copyReg (B := B) (H := H) (s.put 8 (mag x+1)) 9 1 0
    (by simp [State.put, h1]) (by omega)
  let z := (s.put 8 (mag x+1)).put 9 0
  have c := Trace.calcOp (B := B) (H := H) z .minus 10 7 8 (y-(mag x+1))
    (by simp [Arith.eval, z, State.put, h7]) (by omega)
  refine ⟨_, init.seq (b.seq c),
    ((Keeps.put s 8 _ le_rfl).extend (by decide)).extend (by decide), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp, by omega, by decide⟩ <;> simp [z, State.put, h0, h7]

end Close.Divide
