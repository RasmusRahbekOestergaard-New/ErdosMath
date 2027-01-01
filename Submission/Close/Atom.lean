import Submission.Close.Memory

namespace Close
open Boost Boost.RAM Word3.Ram

def lowerAtom : Instr → Cmd
  | .const d z => Literal.int z ;;ₘ writeAt d
  | .copy d i => readAt 5 i ;;ₘ writeAt d
  | .input d i => readAt 3 i ;;ₘ .load 5 3 ;;ₘ writeAt d
  | .load d i => readAt 3 i ;;ₘ indirect ;;ₘ .load 5 5 ;;ₘ writeAt d
  | .store i j => (readAt 3 i ;;ₘ readAt 4 j) ;;ₘ indirect ;;ₘ .store 5 4
  | .bin d op i j => (readAt 3 i ;;ₘ readAt 4 j) ;;ₘ ALU.code op ;;ₘ writeAt d

/-- A single charge for every source tick, including code-dependent constants. -/
def rate (L f : ℕ) := 2*L + Divide.ticks f f + 40

variable {c : Layout} {m : Store} {s : State} {L : ℕ}

theorem atom_run (a : Frame c m s) (ins : Instr) (len : ins.size ≤ L)
    (access : ins.access c.s c.r m) (bound : (ins.value c.input m).natAbs ≤ c.w) :
    ∃ t, Trace c.B c.top (lowerAtom ins) s t (rate L c.f) ∧
      Frame c (ins.step c.input m) t := by
  cases ins with
  | const d z =>
    change d < c.s at access
    change z.natAbs ≤ c.w at bound
    obtain ⟨u, p, ku, hu⟩ := Literal.int_run c.top a.one a.zero z (bound.trans c.small)
    obtain ⟨t, q, at'⟩ := write_run (a.keep (ku.restrict (by decide))) access hu bound
    simp only [Instr.size] at len
    exact ⟨t, (p.seq q).mono (by unfold rate; omega), at'⟩
  | copy d i =>
    obtain ⟨hd, hi⟩ := access
    obtain ⟨u, p, au, _, hu⟩ := read_run a 5 (by decide) le_rfl hi
    obtain ⟨t, q, at'⟩ := write_run au hd hu (a.fits i)
    simp only [Instr.size] at len
    exact ⟨t, (p.seq q).mono (by unfold rate; omega), at'⟩
  | input d i =>
    obtain ⟨hd, hi, hn, hr⟩ := access
    change (c.input (m i).toNat).natAbs ≤ c.w at bound
    obtain ⟨u, p, au, _, hu⟩ := read_run a 3 le_rfl (by decide) hi
    have q := Trace.fetch u 5 3 (m i).toNat (c.input (m i).toNat)
      (by omega) (c.inp hr) (au.input _ hr) (bound.trans c.small)
    let v := u.put 5 (c.input (m i).toNat)
    have av : Frame c m v := au.keep (Keeps.put u 5 _ (by decide))
    obtain ⟨t, b, at'⟩ := write_run av hd rfl bound
    simp only [Instr.size] at len
    exact ⟨t, (p.seq (q.seq b)).mono (by unfold rate; omega), at'⟩
  | load d i =>
    obtain ⟨hd, hi, hn, hs⟩ := access
    change (m (m i).toNat).natAbs ≤ c.w at bound
    obtain ⟨u, p, au, _, hu⟩ := read_run a 3 le_rfl (by decide) hi
    obtain ⟨v, q, av, _, hv⟩ := indirect_run au hs (by omega)
    have b := Trace.fetch v 5 5 (c.base+(m i).toNat) (m (m i).toNat)
      hv (c.ptr hs) (av.work _ hs) (bound.trans c.small)
    let z := v.put 5 (m (m i).toNat)
    have az : Frame c m z := av.keep (Keeps.put v 5 _ (by decide))
    obtain ⟨t, e, at'⟩ := write_run az hd rfl bound
    simp only [Instr.size] at len
    exact ⟨t, (p.seq (q.seq (b.seq e))).mono (by unfold rate; omega), at'⟩
  | store i j =>
    obtain ⟨hi, hj, hn, hs⟩ := access
    obtain ⟨u, p, au, hu, h4⟩ := readPair_run a hi hj
    obtain ⟨v, q, av, kv, hv⟩ := indirect_run au hs (by omega)
    have b := Trace.flush v 5 4 (c.base+(m i).toNat) (m j)
      hv (c.ptr hs) ((kv.low 4 (by decide)).trans h4) ((a.fits j).trans c.small)
    simp only [Instr.size] at len
    exact ⟨_, (p.seq (q.seq b)).mono (by unfold rate; omega), av.update hs (a.fits j)⟩
  | bin d op i j =>
    obtain ⟨hd, hi, hj⟩ := access
    change (op.eval (m i) (m j)).natAbs ≤ c.w at bound
    obtain ⟨u, p, au, hu, h4⟩ := readPair_run a hi hj
    obtain ⟨v, q, kv, hv⟩ := ALU.run c.top c.word c.f c.wide op (a.fits i) (a.fits j)
      au.one au.zero hu h4 bound
    obtain ⟨t, b, at'⟩ := write_run (au.keep (kv.restrict (by decide))) hd hv bound
    simp only [Instr.size] at len
    exact ⟨t, (p.seq (q.seq b)).mono (by unfold rate; omega), at'⟩

end Close
