import Submission.Close.Registers

namespace Close.Literal
open Boost Boost.RAM

/-- Compile-time binary expansion. No multiplication by a literal is hidden
in an instruction. Register 5 is the only destination. -/
def bits : ℕ → ℕ → Cmd
  | 0, _ => .mov 5 1
  | f+1, n =>
      bits f (n / 2) ;;ₘ .bin .plus 5 5 5 ;;ₘ
        (if n % 2 = 0 then .skip else .bin .plus 5 5 0)

def nat (n : ℕ) := bits (n.log2 + 1) n
def int (x : ℤ) := nat x.natAbs ;;ₘ (if x < 0 then .bin .minus 5 1 5 else .skip)

variable {B : ℕ} {s : State}

theorem bits_run (H : ℕ) (h0 : s.reg 0 = 1) (h1 : s.reg 1 = 0)
    (f n : ℕ) (hn : n ≤ B) (hf : n < 2^f) :
    ∃ t, Trace B H (bits f n) s t (2*f + 1) ∧ Keeps 5 s t ∧ t.reg 5 = n := by
  induction f generalizing n with
  | zero =>
    rw [pow_zero] at hf
    have e : n = 0 := by omega
    exact ⟨_, Trace.copyReg s 5 1 0 h1 (by omega), Keeps.put s 5 _ le_rfl,
      by simp [State.put, e]⟩
  | succ f ih =>
    rw [pow_succ] at hf
    obtain ⟨u, run, ku, e⟩ := ih (n / 2) (by omega) (by omega)
    let a : ℤ := (n / 2 : ℕ)
    have p := Trace.calcOp (B := B) (H := H) u .plus 5 5 5 (a+a)
      (by simp [Arith.eval, a, e]) (by unfold a; omega)
    have h0' := (ku.low 0 (by decide)).trans h0
    rw [bits]
    split
    · exact ⟨_, (run.seq (p.seq (.skip _))).mono (by omega), ku.extend le_rfl,
        by change a+a = ↑n; unfold a; omega⟩
    · have q := Trace.calcOp (B := B) (H := H) (u.put 5 (a+a)) .plus 5 5 0 (n : ℤ)
        (by simp [Arith.eval, State.put, h0', a]; omega) (by omega)
      exact ⟨_, (run.seq (p.seq q)).mono (by omega), (ku.extend le_rfl).extend le_rfl, rfl⟩

theorem nat_run (H : ℕ) (h0 : s.reg 0 = 1) (h1 : s.reg 1 = 0) (n : ℕ) (hn : n ≤ B) :
    ∃ t, Trace B H (nat n) s t (2*n + 3) ∧ Keeps 5 s t ∧ t.reg 5 = n := by
  obtain ⟨t, tr, kt, eq⟩ := bits_run H h0 h1 (n.log2+1) n hn Nat.lt_log2_self
  have h := Nat.log2_le_self n
  exact ⟨t, tr.mono (by omega), kt, eq⟩

theorem int_run (H : ℕ) (h0 : s.reg 0 = 1) (h1 : s.reg 1 = 0) (x : ℤ) (hx : x.natAbs ≤ B) :
    ∃ t, Trace B H (int x) s t (2*x.natAbs + 4) ∧ Keeps 5 s t ∧ t.reg 5 = x := by
  obtain ⟨u, run, ku, e⟩ := nat_run H h0 h1 x.natAbs hx
  have h1' := (ku.low 1 (by decide)).trans h1
  unfold int
  split
  · have p := Trace.calcOp (B := B) (H := H) u .minus 5 1 5 x
      (by simp only [Arith.eval, h1', e]; omega) hx
    exact ⟨_, run.seq p, ku.extend le_rfl, rfl⟩
  · exact ⟨_, (run.seq (.skip u)).mono (by omega), ku, by omega⟩

end Close.Literal
