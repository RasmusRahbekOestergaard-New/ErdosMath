import Submission.Close.DivideSign

namespace Close.Divide
open Boost Boost.RAM Word3.Ram

variable {B H w : ℕ} {s : State} {x y q R : ℤ}

theorem finish_run (H : ℕ) (space : 2*w+2 ≤ B) (wantMod : Bool)
    (hx : x.natAbs ≤ w) (hy : y.natAbs ≤ w) (hne : y ≠ 0)
    (h1 : s.reg 1 = 0) (h3 : s.reg 3 = x) (h4 : s.reg 4 = y)
    (a : Acc s (mag x) (den y) R q) (hR : R ≤ den y) :
    ∃ t, Trace B H (finish wantMod) s t 7 ∧ Keeps 5 s t ∧
      t.reg 5 = (op wantMod).eval x y := by
  obtain ⟨dv, md⟩ := euclidean hne a.paid a.positive hR
  have hd : den y ≤ w := by unfold den; split <;> omega
  cases wantMod with
  | true =>
    obtain ⟨t, tr, kt, ht⟩ :=
      makeR_run H space hx hd a.positive hR a.one h3 a.den a.rem
    exact ⟨t, tr.mono (by decide), kt, by simpa [op, Op.eval, hne, md] using ht⟩
  | false =>
    have hq := a.partialQ
    have hp := a.positive
    have hr := a.bounds (hp.trans_le hR)
    have hm : mag x ≤ w := by unfold mag; split <;> omega
    have hw : q ≤ w := by omega
    obtain ⟨v, tr, kv, hv⟩ := makeQ_run H space hx hq hw a.one h1 h3 a.quo
    have hsq : (quotient x q).natAbs ≤ w + 1 := by unfold quotient; split <;> omega
    obtain ⟨t, step, kt, ht⟩ := signQ_run H space hy hsq
      ((kv.low 1 (by decide)).trans h1) ((kv.low 4 (by decide)).trans h4) hv
    exact ⟨t, tr.seq step, kv.trans kt, by simpa [op, Op.eval, hne, dv] using ht⟩

/-- No stored division oracle or variable-width immediate. The same code
works for every f and w. The two nested loops take at most
(6*f+11)*f + 2 steps, including their exiting tests. -/
theorem run (H : ℕ) (space : 2*w+2 ≤ B) (f : ℕ) (wide : (w : ℤ) < 2^f)
    (wantMod : Bool) (hx : x.natAbs ≤ w) (hy : y.natAbs ≤ w)
    (h0 : s.reg 0 = 1) (h1 : s.reg 1 = 0) (h3 : s.reg 3 = x) (h4 : s.reg 4 = y) :
    ∃ t, Trace B H (code wantMod) s t (ticks f f + 18) ∧ Keeps 5 s t ∧
      t.reg 5 = (op wantMod).eval x y := by
  obtain ⟨u, norm, ku, h7, h6⟩ := normalize_run H space hy h0 h1 h4
  have h0u := (ku.low 0 (by decide)).trans h0
  have h1u := (ku.low 1 (by decide)).trans h1
  have h3u := (ku.low 3 (by decide)).trans h3
  have hd : 0 ≤ den y ∧ den y ≤ w := by unfold den; split <;> omega
  have guard : (u.reg 6).natAbs ≤ B := by omega
  by_cases zero : y = 0
  · have dy : den y = 0 := by simp [den, zero]
    have end0 := Trace.copyReg (B := B) (H := H) u 5 1 0 h1u (by omega)
    have c := Trace.yes 6 (start ;;ₘ divideLoop ;;ₘ finish wantMod) guard (by omega) end0
    refine ⟨_, (norm.seq c).mono (by omega),
      (ku.restrict (by decide : 5 ≤ 6)).extend le_rfl, ?_⟩
    cases wantMod <;> simp [State.put, op, Op.eval, zero]
  · have hypos : 0 < den y := by unfold den; split <;> omega
    have hxle : mag x ≤ w := by unfold mag; split <;> omega
    obtain ⟨v, init, kv, av⟩ := start_run H space hx hypos hd.2 h0u h1u h3u h7
    obtain ⟨z, R, q, loopTrace, kz, az, hR⟩ := loop_run H space hxle hypos hd.2 f wide f
      (show mag x + 1 ≤ 2^f by omega) av
    have preserved := ku.trans ((kv.trans kz).restrict (by decide))
    obtain ⟨t, last, kt, val⟩ := finish_run H space wantMod hx hy zero
      ((preserved.low 1 (by decide)).trans h1) ((preserved.low 3 (by decide)).trans h3)
      ((preserved.low 4 (by decide)).trans h4) az hR
    have c := Trace.no 6 (.mov 5 1) guard (by omega) (init.seq (loopTrace.seq last))
    exact ⟨t, (norm.seq c).mono (by omega), (preserved.restrict (by decide)).trans kt, val⟩

end Close.Divide
