import Submission.Close.ALU

/-! The source RAM has two tapes. Their physical addresses are j and base+j.
Only the initial setup writes register 2. No allocation command is used. -/

namespace Close
open Boost Boost.RAM Word3.Ram

structure Layout where
  input : Store
  r : ℕ
  s : ℕ
  w : ℕ
  base : ℕ
  B : ℕ
  f : ℕ
  sep : r ≤ base
  room : base + s ≤ B
  word : 2*w + 2 ≤ B
  wide : (w : ℤ) < 2^f

def Layout.top (c : Layout) := c.base + c.s

structure Frame (c : Layout) (m : Store) (s : State) : Prop where
  one : s.reg 0 = 1
  zero : s.reg 1 = 0
  base : s.reg 2 = c.base
  input : ∀ i, i < c.r → s.mem i = c.input i
  work : ∀ i, i < c.s → s.mem (c.base+i) = m i
  fits : Fits c.w m

variable {c : Layout} {m : Store} {s t : State} {i j r : ℕ} {v : ℤ}

theorem Layout.small (c : Layout) : c.w ≤ c.B := by have := c.word; omega

theorem Layout.index (c : Layout) (h : i < c.s) : i ≤ c.B := by
  have := c.room
  omega

theorem Layout.ptr (c : Layout) (h : i < c.s) : c.base + i < c.top :=
  Nat.add_lt_add_left h _

theorem Layout.inp (c : Layout) (h : i < c.r) : i < c.top := by
  have := c.sep
  unfold Layout.top
  omega

theorem Frame.keep (a : Frame c m s) (k : Keeps 3 s t) : Frame c m t := by
  refine ⟨(k.low 0 (by decide)).trans a.one, (k.low 1 (by decide)).trans a.zero,
    (k.low 2 (by decide)).trans a.base, ?_, ?_, a.fits⟩
  · rw [k.mem]
    exact a.input
  · rw [k.mem]
    exact a.work

theorem Frame.update (a : Frame c m s) (hi : i < c.s) (hv : v.natAbs ≤ c.w) :
    Frame c (Word3.Ram.set m i v) (s.write (c.base+i) v) := by
  refine ⟨a.one, a.zero, a.base, ?_, ?_, ?_⟩
  · intro j hj
    have sep := c.sep
    simp only [State.write, if_neg (show j ≠ c.base+i by omega), a.input j hj]
  · intro j hj
    simp only [State.write, Nat.add_left_cancel_iff, Word3.Ram.set, a.work j hj]
  · intro j
    unfold Word3.Ram.set
    split
    · exact hv
    · exact a.fits _

def staticPtr (i : ℕ) : Cmd := Literal.nat i ;;ₘ .bin .plus 5 2 5
def readAt (r i : ℕ) : Cmd := staticPtr i ;;ₘ .load r 5
def writeAt (i : ℕ) : Cmd := .mov 3 5 ;;ₘ staticPtr i ;;ₘ .store 5 3
def indirect : Cmd := .bin .plus 5 2 3

theorem static_run (a : Frame c m s) (hi : i < c.s) :
    ∃ t, Trace c.B c.top (staticPtr i) s t (2*i+4) ∧ Keeps 5 s t ∧
      t.reg 5 = ↑(c.base+i) := by
  obtain ⟨u, b, k, e⟩ := Literal.nat_run c.top a.one a.zero i (c.index hi)
  have h2 := (k.low 2 (by decide)).trans a.base
  have hle := (c.ptr hi).le.trans c.room
  have p := Trace.calcOp (B := c.B) (H := c.top) u .plus 5 2 5 ↑(c.base+i)
    (by simp [Arith.eval, h2, e]) (by omega)
  exact ⟨_, b.seq p, k.extend le_rfl, rfl⟩

theorem read_run (a : Frame c m s) (r : ℕ) (lo : 3 ≤ r) (hi : r ≤ 5) (hj : j < c.s) :
    ∃ t, Trace c.B c.top (readAt r j) s t (2*j+5) ∧ Frame c m t ∧ Keeps r s t ∧
      t.reg r = m j := by
  obtain ⟨u, b, k, e⟩ := static_run a hj
  have au := a.keep (k.restrict (by decide))
  have p := Trace.fetch u r 5 (c.base+j) (m j) e (c.ptr hj) (au.work j hj)
    ((a.fits j).trans c.small)
  have keep : Keeps r s (u.put r (m j)) := (k.restrict hi).extend le_rfl
  exact ⟨_, b.seq p, a.keep (keep.restrict lo), keep, by simp [State.put]⟩

theorem write_run (a : Frame c m s) (hi : i < c.s) (e : s.reg 5 = v) (hv : v.natAbs ≤ c.w) :
    ∃ t, Trace c.B c.top (writeAt i) s t (2*i+6) ∧ Frame c (Word3.Ram.set m i v) t := by
  have p := Trace.copyReg (H := c.top) s 3 5 v e (hv.trans c.small)
  have au := a.keep (Keeps.put s 3 v le_rfl)
  obtain ⟨u, b, k, addr⟩ := static_run au hi
  have h3 : u.reg 3 = v := k.low 3 (by decide)
  have q := Trace.flush u 5 3 (c.base+i) v addr (c.ptr hi) h3 (hv.trans c.small)
  exact ⟨_, (p.seq (b.seq q)).mono (by omega),
    (au.keep (k.restrict (by decide))).update hi hv⟩

theorem indirect_run (a : Frame c m s) (hi : i < c.s) (h3 : s.reg 3 = ↑i) :
    ∃ t, Trace c.B c.top indirect s t 1 ∧ Frame c m t ∧ Keeps 5 s t ∧
      t.reg 5 = ↑(c.base+i) := by
  have hle := (c.ptr hi).le.trans c.room
  have p := Trace.calcOp (B := c.B) (H := c.top) s .plus 5 2 3 ↑(c.base+i)
    (by simp [Arith.eval, a.base, h3]) (by omega)
  exact ⟨_, p, a.keep (Keeps.put s 5 _ (by decide)), Keeps.put s 5 _ le_rfl, rfl⟩

theorem readPair_run (a : Frame c m s) (hi : i < c.s) (hj : j < c.s) :
    ∃ t, Trace c.B c.top (readAt 3 i ;;ₘ readAt 4 j) s t (2*i+5+(2*j+5)) ∧
      Frame c m t ∧ t.reg 3 = m i ∧ t.reg 4 = m j := by
  obtain ⟨u, p, au, _, h3⟩ := read_run a 3 le_rfl (by decide) hi
  obtain ⟨t, q, at', k, h4⟩ := read_run au 4 (by decide) (by decide) hj
  exact ⟨t, p.seq q, at', (k.low 3 (by decide)).trans h3, h4⟩

end Close
