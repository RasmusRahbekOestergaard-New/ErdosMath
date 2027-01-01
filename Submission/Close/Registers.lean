import Submission.Close.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Close
open Boost Boost.RAM

variable {B H k l : ℕ} {s t u : State}

/-- Only scratch registers starting at k may have changed. -/
structure Keeps (k : ℕ) (s t : State) : Prop where
  mem : t.mem = s.mem
  low : ∀ i, i < k → t.reg i = s.reg i

theorem Keeps.refl (k) (s : State) : Keeps k s s := ⟨rfl, fun _ _ => rfl⟩

theorem Keeps.trans (a : Keeps k s t) (b : Keeps k t u) : Keeps k s u :=
  ⟨b.mem.trans a.mem, fun i hi => (b.low i hi).trans (a.low i hi)⟩

theorem Keeps.restrict (a : Keeps k s t) (h : l ≤ k) : Keeps l s t :=
  ⟨a.mem, fun i hi => a.low i (hi.trans_le h)⟩

theorem Keeps.put (s : State) (r : ℕ) (v : ℤ) (h : k ≤ r) :
    Keeps k s (s.put r v) := by
  refine ⟨rfl, fun j hj => ?_⟩
  simp only [State.put, if_neg (show j ≠ r by omega)]

theorem Keeps.extend (a : Keeps k s t) {r : ℕ} {v : ℤ} (h : k ≤ r) :
    Keeps k s (t.put r v) := a.trans (Keeps.put t r v h)

/-- Explicit arithmetic postvalues avoid symbolic expansion of a long register file. -/
theorem Trace.calcOp (s : State) (op : Arith) (r j k : ℕ) (v : ℤ)
    (e : op.eval (s.reg j) (s.reg k) = v) (h : v.natAbs ≤ B) :
    Trace B H (.bin op r j k) s (s.put r v) 1 := by
  subst v
  exact .bin s op r j k h

theorem Trace.copyReg (s : State) (r j : ℕ) (v : ℤ)
    (e : s.reg j = v) (h : v.natAbs ≤ B) :
    Trace B H (.mov r j) s (s.put r v) 1 := by
  subst v
  exact .mov s r j h

theorem Trace.fetch (s : State) (r j a : ℕ) (v : ℤ)
    (e : s.reg j = a) (ha : a < H) (ev : s.mem a = v) (h : v.natAbs ≤ B) :
    Trace B H (.load r j) s (s.put r v) 1 := by
  subst v
  exact .load r j e ha h

theorem Trace.flush (s : State) (j k a : ℕ) (v : ℤ)
    (e : s.reg j = a) (ha : a < H) (ev : s.reg k = v) (h : v.natAbs ≤ B) :
    Trace B H (.store j k) s (s.write a v) 1 := by
  subst v
  exact .store j k e ha h

/-- A sequence can be peeled even in the presence of clock weakening. -/
theorem Trace.split {p q : Cmd} {n : ℕ} (a : Trace B H (p ;;ₘ q) s t n) :
    ∃ u i j, Trace B H p s u i ∧ Trace B H q u t j ∧ i + j ≤ n := by
  generalize he : (p ;;ₘ q) = c at a
  induction a with
  | seq left right _ _ =>
    cases he
    exact ⟨_, _, _, left, right, le_rfl⟩
  | mono _ h ih =>
    obtain ⟨u, i, j, hi, hj, hij⟩ := ih he
    exact ⟨u, i, j, hi, hj, hij.trans h⟩
  | _ => cases he

/-- One outer iteration ends immediately before the test at the end of the next
prefix. This charges the next evaluation of the guard exactly once. -/
theorem Trace.repeatFrom {body check : Cmd} {i a b : ℕ}
    (left : Trace B H body s u a)
    (right : Trace B H (check ;;ₘ .loop i (body ;;ₘ check)) u t b)
    (bound : (s.reg i).natAbs ≤ B) (yes : s.reg i < 0) :
    Trace B H (.loop i (body ;;ₘ check)) s t (a + b + 2) := by
  obtain ⟨z, f, g, test, rest, h⟩ := right.split
  exact (Trace.more i bound yes (left.seq test) rest).mono (by omega)

end Close
