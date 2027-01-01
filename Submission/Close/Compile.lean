import Submission.Close.Atom

namespace Close
open Boost Boost.RAM Word3.Ram

/-- A source nonzero test becomes a negative test without squaring. -/
def flag (i : ℕ) : Cmd :=
  readAt 3 i ;;ₘ .cond 3 (.bin .minus 5 1 0) (.bin .minus 5 1 3)

def lower : Code → Cmd
  | .skip => .skip
  | .atom a => lowerAtom a
  | .seq a b => lower a ;;ₘ lower b
  | .test i a b => flag i ;;ₘ .cond 5 (lower b) (lower a)
  | .loop i a => flag i ;;ₘ .loop 5 (lower a ;;ₘ flag i)

variable {c : Layout} {m n : Store} {s : State} {L t i : ℕ} {p : Code}

theorem flag_run (a : Frame c m s) (hi : i < c.s) :
    ∃ u, Trace c.B c.top (flag i) s u (2*i+8) ∧ Frame c m u ∧
      (u.reg 5).natAbs ≤ c.B ∧ (u.reg 5 < 0 ↔ m i ≠ 0) := by
  obtain ⟨v, b, av, _, e⟩ := read_run a 3 le_rfl (by decide) hi
  have hb := (a.fits i).trans c.small
  have hw := c.word
  have hv : (v.reg 3).natAbs ≤ c.B := by omega
  by_cases h : m i < 0
  · have q := Trace.calcOp (B := c.B) (H := c.top) v .minus 5 1 0 (-1)
      (by simp [Arith.eval, av.zero, av.one]) (by omega)
    exact ⟨_, b.seq (.yes 3 (.bin .minus 5 1 3) hv (by omega) q),
      av.keep (Keeps.put v 5 _ (by decide)), by change (-1:ℤ).natAbs ≤ c.B; omega,
      by change ((-1:ℤ) < 0 ↔ m i ≠ 0); omega⟩
  · have q := Trace.calcOp (B := c.B) (H := c.top) v .minus 5 1 3 (-(m i))
      (by simp [Arith.eval, av.zero, e]) (by omega)
    exact ⟨_, b.seq (.no 3 (.bin .minus 5 1 0) hv (by omega) q),
      av.keep (Keeps.put v 5 _ (by decide)), by change (-(m i)).natAbs ≤ c.B; omega,
      by change (-(m i) < 0 ↔ m i ≠ 0); omega⟩

theorem flag_cost (f : ℕ) (hi : i ≤ L) : 2*i+8+2 ≤ rate L f := by
  unfold rate
  omega

/-- The program is independent of all bounds in c. The same proof
covers input-dependent branches and all terminating loop counts. -/
theorem compile (h : Run c.input c.r c.s c.w p m n t) (len : p.size ≤ L)
    (a : Frame c m s) :
    ∃ z, Trace c.B c.top (lower p) s z (rate L c.f * t) ∧ Frame c n z := by
  induction h generalizing s with
  | skip => exact ⟨s, (Trace.skip s).mono (Nat.zero_le _), a⟩
  | @atom m ins addr word =>
    simp only [Code.size] at len
    obtain ⟨z, tr, az⟩ := atom_run a ins (show ins.size ≤ L by omega) addr word
    exact ⟨z, tr.mono (by omega), az⟩
  | @seq p q m v z t u first second ih jh =>
    simp only [Code.size] at len
    obtain ⟨x, h1, ax⟩ := ih (by omega) a
    obtain ⟨y, h2, ay⟩ := jh (by omega) ax
    exact ⟨y, (h1.seq h2).mono (by simp only [Nat.mul_add]; omega), ay⟩
  | @test i p q m v t slot body ih =>
    simp only [Code.size] at len
    have cost := flag_cost c.f (show i ≤ L by omega)
    obtain ⟨x, fl, ax, hb, he⟩ := flag_run a slot
    have hlen : (if m i = 0 then p else q).size ≤ L := by split <;> omega
    obtain ⟨y, branch, ay⟩ := ih hlen ax
    by_cases hz : m i = 0
    · rw [if_pos hz] at branch
      have step := Trace.no 5 (lower q) hb (by simpa [he] using hz) branch
      exact ⟨y, (fl.seq step).mono (by simp only [Nat.mul_add]; omega), ay⟩
    · rw [if_neg hz] at branch
      have step := Trace.yes 5 (lower p) hb (he.mpr hz) branch
      exact ⟨y, (fl.seq step).mono (by simp only [Nat.mul_add]; omega), ay⟩
  | @stop i body m slot done =>
    simp only [Code.size] at len
    have cost := flag_cost c.f (show i ≤ L by omega)
    obtain ⟨x, fl, ax, hb, he⟩ := flag_run a slot
    have stop := Trace.stop (H := c.top) x 5 (lower body ;;ₘ flag i) hb (by simpa [he] using done)
    exact ⟨x, (fl.seq stop).mono (by omega), ax⟩
  | @next i p m x y t u slot more body tail ih jh =>
    have hlen := len
    simp only [Code.size] at len
    have cost := flag_cost c.f (show i ≤ L by omega)
    obtain ⟨v, fl, av, hb, he⟩ := flag_run a slot
    obtain ⟨z, step, az⟩ := ih (by omega) av
    obtain ⟨w, rest, aw⟩ := jh hlen az
    rw [lower] at rest
    have loopTrace := Trace.repeatFrom step rest hb (he.mpr more)
    exact ⟨w, (fl.seq loopTrace).mono (by simp only [Nat.mul_add]; omega), aw⟩

end Close
