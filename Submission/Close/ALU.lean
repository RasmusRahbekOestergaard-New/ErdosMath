import Submission.Close.Divide
import Submission.Close.Literal

namespace Close.ALU
open Boost Boost.RAM Word3.Ram

def less : Cmd := .bin .minus 5 3 4 ;;ₘ .cond 5 (.mov 5 0) (.mov 5 1)
def otherSide : Cmd := .bin .minus 5 4 3 ;;ₘ .cond 5 (.mov 5 1) (.mov 5 0)
def equal : Cmd := .bin .minus 5 3 4 ;;ₘ .cond 5 (.mov 5 1) otherSide

def code : Op → Cmd
  | .add => .bin .plus 5 3 4
  | .sub => .bin .minus 5 3 4
  | .mul => .bin .times 5 3 4
  | .div => Divide.code false
  | .mod => Divide.code true
  | .lt => less
  | .eq => equal

variable {B H w : ℕ} {s : State} {x y : ℤ}

theorem less_run (H : ℕ) (space : 2*w+2 ≤ B) (hx : x.natAbs ≤ w) (hy : y.natAbs ≤ w)
    (h0 : s.reg 0 = 1) (h1 : s.reg 1 = 0) (h3 : s.reg 3 = x) (h4 : s.reg 4 = y) :
    ∃ t, Trace B H less s t 4 ∧ Keeps 5 s t ∧ t.reg 5 = Op.lt.eval x y := by
  have a := Trace.calcOp (B := B) (H := H) s .minus 5 3 4 (x-y)
    (by simp [Arith.eval, h3, h4]) (by omega)
  let v := s.put 5 (x-y)
  have hv : v.reg 5 = x-y := rfl
  have hb : (v.reg 5).natAbs ≤ B := by omega
  by_cases h : x < y
  · have b := Trace.copyReg (B := B) (H := H) v 5 0 1 (by simp [v, State.put, h0]) (by omega)
    exact ⟨_, a.seq (.yes 5 _ hb (show v.reg 5 < 0 by omega) b), (Keeps.put s 5 _ le_rfl).extend le_rfl,
      by simp [State.put, Op.eval, h]⟩
  · have b := Trace.copyReg (B := B) (H := H) v 5 1 0 (by simp [v, State.put, h1]) (by omega)
    exact ⟨_, a.seq (.no 5 _ hb (show ¬ v.reg 5 < 0 by omega) b), (Keeps.put s 5 _ le_rfl).extend le_rfl,
      by simp [State.put, Op.eval, h]⟩

theorem equal_run (H : ℕ) (space : 2*w+2 ≤ B) (hx : x.natAbs ≤ w) (hy : y.natAbs ≤ w)
    (h0 : s.reg 0 = 1) (h1 : s.reg 1 = 0) (h3 : s.reg 3 = x) (h4 : s.reg 4 = y) :
    ∃ t, Trace B H equal s t 7 ∧ Keeps 5 s t ∧ t.reg 5 = Op.eq.eval x y := by
  have a := Trace.calcOp (B := B) (H := H) s .minus 5 3 4 (x-y)
    (by simp [Arith.eval, h3, h4]) (by omega)
  let v := s.put 5 (x-y)
  have hv : v.reg 5 = x-y := rfl
  have hb : (v.reg 5).natAbs ≤ B := by omega
  by_cases h : x < y
  · have b := Trace.copyReg (B := B) (H := H) v 5 1 0 (by simp [v, State.put, h1]) (by omega)
    exact ⟨_, (a.seq (.yes 5 otherSide hb (show v.reg 5 < 0 by omega) b)).mono (by decide),
      (Keeps.put s 5 _ le_rfl).extend le_rfl, by simp [State.put, Op.eval, h.ne]⟩
  · have b := Trace.calcOp (B := B) (H := H) v .minus 5 4 3 (y-x)
      (by simp [Arith.eval, v, State.put, h3, h4]) (by omega)
    let u := v.put 5 (y-x)
    have hu : u.reg 5 = y-x := rfl
    have hu' : (u.reg 5).natAbs ≤ B := by omega
    have ku : Keeps 5 s u := (Keeps.put s 5 _ le_rfl).extend le_rfl
    by_cases l : y < x
    · have c := Trace.copyReg (B := B) (H := H) u 5 1 0
        (by simp [u, v, State.put, h1]) (by omega)
      have d := b.seq (.yes 5 (.mov 5 0) hu' (show u.reg 5 < 0 by omega) c)
      exact ⟨_, a.seq (.no 5 (.mov 5 1) hb (show ¬ v.reg 5 < 0 by omega) d), ku.extend le_rfl,
        by simp [State.put, Op.eval, l.ne']⟩
    · have c := Trace.copyReg (B := B) (H := H) u 5 0 1
        (by simp [u, v, State.put, h0]) (by omega)
      have d := b.seq (.no 5 (.mov 5 1) hu' (show ¬ u.reg 5 < 0 by omega) c)
      exact ⟨_, a.seq (.no 5 (.mov 5 1) hb (show ¬ v.reg 5 < 0 by omega) d), ku.extend le_rfl,
        by simp [State.put, Op.eval, show x = y by omega]⟩

theorem run (H : ℕ) (space : 2*w+2 ≤ B) (f : ℕ) (wide : (w : ℤ) < 2^f)
    (op : Op) (hx : x.natAbs ≤ w) (hy : y.natAbs ≤ w)
    (h0 : s.reg 0 = 1) (h1 : s.reg 1 = 0) (h3 : s.reg 3 = x) (h4 : s.reg 4 = y)
    (result : (op.eval x y).natAbs ≤ w) :
    ∃ t, Trace B H (code op) s t (Divide.ticks f f + 18) ∧ Keeps 5 s t ∧
      t.reg 5 = op.eval x y := by
  have bound : (op.eval x y).natAbs ≤ B := result.trans (by omega)
  cases op with
  | div => exact Divide.run H space f wide false hx hy h0 h1 h3 h4
  | mod => exact Divide.run H space f wide true hx hy h0 h1 h3 h4
  | lt =>
    obtain ⟨t, a, k, e⟩ := less_run H space hx hy h0 h1 h3 h4
    exact ⟨t, a.mono (by omega), k, e⟩
  | eq =>
    obtain ⟨t, a, k, e⟩ := equal_run H space hx hy h0 h1 h3 h4
    exact ⟨t, a.mono (by omega), k, e⟩
  | add =>
    have a := Trace.calcOp (H := H) s .plus 5 3 4 _ (by rw [h3,h4]; rfl) bound
    exact ⟨_, a.mono (by omega), Keeps.put s 5 _ le_rfl, rfl⟩
  | sub =>
    have a := Trace.calcOp (H := H) s .minus 5 3 4 _ (by rw [h3,h4]; rfl) bound
    exact ⟨_, a.mono (by omega), Keeps.put s 5 _ le_rfl, rfl⟩
  | mul =>
    have a := Trace.calcOp (H := H) s .times 5 3 4 _ (by rw [h3,h4]; rfl) bound
    exact ⟨_, a.mono (by omega), Keeps.put s 5 _ le_rfl, rfl⟩

end Close.ALU
