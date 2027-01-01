import Submission.Close.DivideLoop

namespace Close.Divide
open Boost Boost.RAM Word3.Ram

def quotient (x q : ℤ) : ℤ := if x < 0 then -q-1 else q
def residual (x d R : ℤ) : ℤ := if x < 0 then d-R else R-1
def orient (y q : ℤ) : ℤ := if y < 0 then -q else q

/-- The Euclidean rule includes negative dividends divisible by the divisor.
The offset of one is essential in that case. -/
theorem euclidean {x y R q : ℤ} (hy : y ≠ 0)
    (paid : mag x + 1 = R + den y * q) (hr : 0 < R) (hR : R ≤ den y) :
    x / y = orient y (quotient x q) ∧ x % y = residual x (den y) R := by
  have hd : 0 < den y := hr.trans_le hR
  let r := residual x (den y) R
  let k := quotient x q
  have hr0 : 0 ≤ r := by unfold r residual; split <;> omega
  have hr1 : r < den y := by unfold r residual; split <;> omega
  have e : x = r + den y * k := by
    unfold r k residual quotient
    unfold mag at paid
    by_cases hx : x < 0
    · simp only [if_pos hx] at paid ⊢
      linarith only [paid]
    · simp only [if_neg hx] at paid ⊢
      omega
  have dv : x / den y = k := by
    calc
      x / den y = (r + den y * k) / den y := congrArg (fun z => z / den y) e
      _ = k := by rw [Int.add_mul_ediv_left _ _ hd.ne', Int.ediv_eq_zero_of_lt hr0 hr1, zero_add]
  have md : x % den y = r := by
    calc
      x % den y = (r + den y * k) % den y := congrArg (fun z => z % den y) e
      _ = r := by rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hr1]
  change x / y = orient y k ∧ x % y = r
  by_cases h : y < 0
  · simp only [den, if_pos h, Int.ediv_neg, Int.emod_neg] at dv md
    simp only [orient, if_pos h]
    exact ⟨by omega, md⟩
  · simp only [den, if_neg h] at dv md
    simp only [orient, if_neg h]
    exact ⟨dv, md⟩

def normalize : Cmd :=
  .cond 4 (.bin .minus 7 1 4) (.mov 7 4) ;;ₘ .bin .minus 6 7 0

def makeQ : Cmd :=
  .cond 3 (.bin .minus 5 1 9 ;;ₘ .bin .minus 5 5 0) (.mov 5 9)
def signQ : Cmd := .cond 4 (.bin .minus 5 1 5) .skip
def makeR : Cmd := .cond 3 (.bin .minus 5 7 8) (.bin .minus 5 8 0)
def finish (wantMod : Bool) : Cmd := if wantMod then makeR else makeQ ;;ₘ signQ

def op (wantMod : Bool) : Op := if wantMod then .mod else .div

def code (wantMod : Bool) : Cmd :=
  normalize ;;ₘ .cond 6 (.mov 5 1) (start ;;ₘ divideLoop ;;ₘ finish wantMod)

variable {B H w : ℕ} {s : State} {x y q R : ℤ}

theorem normalize_run (H : ℕ) (space : 2*w+2 ≤ B)
    (hy : y.natAbs ≤ w) (h0 : s.reg 0 = 1) (h1 : s.reg 1 = 0) (h4 : s.reg 4 = y) :
    ∃ t, Trace B H normalize s t 4 ∧ Keeps 6 s t ∧
      t.reg 7 = den y ∧ t.reg 6 = den y - 1 := by
  have ha : (s.reg 4).natAbs ≤ B := by omega
  have hd : 0 ≤ den y ∧ den y ≤ w := by unfold den; split <;> omega
  have init : Trace B H (.cond 4 (.bin .minus 7 1 4) (.mov 7 4)) s (s.put 7 (den y)) 3 := by
    by_cases h : y < 0
    · exact .yes 4 _ ha (by omega) (.calcOp s .minus 7 1 4 _
        (by simp [Arith.eval, h1, h4, den, h]) (by omega))
    · exact .no 4 _ ha (by omega) (.copyReg s 7 4 _ (by simp [h4, den, h]) (by omega))
  have guard := Trace.calcOp (B := B) (H := H) (s.put 7 (den y)) .minus 6 7 0 (den y-1)
    (by simp [Arith.eval, State.put, h0]) (by omega)
  exact ⟨_, init.seq guard, (Keeps.put s 7 _ (by decide : 6 ≤ 7)).extend le_rfl, rfl, rfl⟩

theorem makeQ_run (H : ℕ) (space : 2*w+2 ≤ B) (hx : x.natAbs ≤ w)
    (hq : 0 ≤ q) (hw : q ≤ w) (h0 : s.reg 0 = 1) (h1 : s.reg 1 = 0)
    (h3 : s.reg 3 = x) (h9 : s.reg 9 = q) :
    ∃ t, Trace B H makeQ s t 4 ∧ Keeps 5 s t ∧ t.reg 5 = quotient x q := by
  have ha : (s.reg 3).natAbs ≤ B := by omega
  by_cases h : x < 0
  · have a := Trace.calcOp (B := B) (H := H) s .minus 5 1 9 (-q)
      (by simp [Arith.eval, h1, h9]) (by omega)
    have b := Trace.calcOp (B := B) (H := H) (s.put 5 (-q)) .minus 5 5 0 (-q-1)
      (by simp [Arith.eval, State.put, h0]) (by omega)
    exact ⟨_, Trace.yes 3 (.mov 5 9) ha (by omega) (a.seq b),
      (Keeps.put s 5 _ le_rfl).extend le_rfl, by simp [State.put, quotient, h]⟩
  · have a := Trace.copyReg (B := B) (H := H) s 5 9 q h9 (by omega)
    exact ⟨_, (Trace.no 3 (.bin .minus 5 1 9 ;;ₘ .bin .minus 5 5 0) ha (by omega) a).mono
      (by decide), Keeps.put s 5 _ le_rfl, by simp [State.put, quotient, h]⟩

theorem signQ_run (H : ℕ) (space : 2*w+2 ≤ B) (hy : y.natAbs ≤ w)
    (hq : q.natAbs ≤ w + 1) (h1 : s.reg 1 = 0) (h4 : s.reg 4 = y) (h5 : s.reg 5 = q) :
    ∃ t, Trace B H signQ s t 3 ∧ Keeps 5 s t ∧ t.reg 5 = orient y q := by
  have ha : (s.reg 4).natAbs ≤ B := by omega
  by_cases h : y < 0
  · have a := Trace.calcOp (B := B) (H := H) s .minus 5 1 5 (-q)
      (by simp [Arith.eval, h1, h5]) (by omega)
    exact ⟨_, Trace.yes 4 .skip ha (by omega) a, Keeps.put s 5 _ le_rfl,
      by simp [State.put, orient, h]⟩
  · exact ⟨_, (Trace.no 4 (.bin .minus 5 1 5) ha (by omega) (.skip s)).mono (by decide),
      .refl _ _, by simp [orient, h, h5]⟩

theorem makeR_run (H : ℕ) (space : 2*w+2 ≤ B) (hx : x.natAbs ≤ w) (hy : y ≤ w)
    (hr : 0 < R) (hR : R ≤ y) (h0 : s.reg 0 = 1) (h3 : s.reg 3 = x)
    (h7 : s.reg 7 = y) (h8 : s.reg 8 = R) :
    ∃ t, Trace B H makeR s t 3 ∧ Keeps 5 s t ∧ t.reg 5 = residual x y R := by
  have ha : (s.reg 3).natAbs ≤ B := by omega
  by_cases h : x < 0
  · have a := Trace.calcOp (B := B) (H := H) s .minus 5 7 8 (y-R)
      (by simp [Arith.eval, h7, h8]) (by omega)
    exact ⟨_, Trace.yes 3 (.bin .minus 5 8 0) ha (by omega) a, Keeps.put s 5 _ le_rfl,
      by simp [State.put, residual, h]⟩
  · have a := Trace.calcOp (B := B) (H := H) s .minus 5 8 0 (R-1)
      (by simp [Arith.eval, h8, h0]) (by omega)
    exact ⟨_, Trace.no 3 (.bin .minus 5 7 8) ha (by omega) a, Keeps.put s 5 _ le_rfl,
      by simp [State.put, residual, h]⟩

end Close.Divide
