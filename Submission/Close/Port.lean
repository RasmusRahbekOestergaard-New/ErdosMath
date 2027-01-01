import Submission.Close.Setup

namespace Close.Port
open Boost Boost.RAM Word3.Ram

def body (a b : ℕ) (p : Code) (o : Option ℕ) :=
  prepare a b ;;ₘ lower p ;;ₘ requested o

/-- This is a List EndStatement.Instr. None exits with accept, some i tests
a nonzero answer in work cell i. -/
def native (a b : ℕ) (p : Code) (o : Option ℕ) : List EndStatement.Instr :=
  Native.program o.isSome (body a b p o)

def time (a b : ℕ) (p : Code) (o : Option ℕ) (f t : ℕ) :=
  setupTime a b + (rate p.size f * t + extra o) + 4

variable {a b n s w f t T W : ℕ} {xs : List ℤ} {m : Store} {p : Code} {o : Option ℕ}

theorem connect (wide : (w : ℤ) < 2^f) (len : xs.length = a*n+b)
    (run : Run (tape n xs) (1+xs.length) s w p blank m t) (slot : valid s o) :
    ∃ z, Trace (bound a b n xs s w) (peak xs s) (body a b p o)
        (Native.initial ((n:ℤ)::xs)) z (setupTime a b + (rate p.size f * t + extra o)) ∧
      Frame (layout a b n xs s w f wide) m z ∧
      (o.isSome = true → (z.reg 5).natAbs ≤ bound a b n xs s w) ∧
      Native.verdict o.isSome z = answer m o := by
  obtain ⟨u, prep, au⟩ := prepare_run s w f wide len
  obtain ⟨v, mid, av⟩ := compile (c := layout a b n xs s w f wide) run le_rfl au
  obtain ⟨z, last, az, good, answer'⟩ := requested_run av o slot
  exact ⟨z, prep.seq (mid.seq last), az, good, answer'⟩

/-- For every word width above the threshold the original machine returns
the same signed outputs. The two arrays occupy exactly the range
[0, 1 + xs.length + s). All scratch registers have fixed negative addresses. -/
theorem execute (wide : (w : ℤ) < 2^f) (len : xs.length = a*n+b)
    (run : Run (tape n xs) (1+xs.length) s w p blank m t) (slot : valid s o)
    (hw : 0 < W) (hb : bound a b n xs s w < 2^(W-1)) (ht : time a b p o f t ≤ T) :
    ∃ M, EndStatement.exec (native a b p o) T 0
        (EndStatement.loadWords W ((n:ℤ)::xs)) = some (answer m o, M) ∧
      ∀ i, i < s → (M (1+xs.length+i : ℕ)).toInt = m i := by
  obtain ⟨z, tr, az, good, out⟩ := connect wide len run slot
  have h1 : 1 ≤ bound a b n xs s w := by unfold bound; omega
  have hsp : peak xs s ≤ bound a b n xs s w := by unfold bound; omega
  have done := Native.execute o.isSome tr hw hb h1 hsp good ht
  rw [out] at done
  refine ⟨flat W z, done, ?_⟩
  intro i hi
  have e : z.mem (1+xs.length+i) = m i := az.work i hi
  have hr : (m i).natAbs ≤ w := az.fits i
  rw [flat_nat, e, signed hw (by unfold bound at hb; omega)]

/-- The direct, distinct-position statement in the unmodified EndStatement. -/
theorem decision {x : Fin n → ℤ} {i : ℕ}
    (run : Run (tape n (List.ofFn x)) (1+n) s w p blank m t)
    (slot : i < s) (correct : m i ≠ 0 ↔ EndStatement.ThreeSum.yes x)
    (wide : (w : ℤ) < 2^f) (hw : 0 < W)
    (hb : bound 1 0 n (List.ofFn x) s w < 2^(W-1)) (ht : time 1 0 p (some i) f t ≤ T) :
    EndStatement.ThreeSum.SolvedBy x (native 1 0 p (some i)) W T := by
  have len : (List.ofFn x).length = 1*n+0 := by simp
  have h : Run (tape n (List.ofFn x)) (1+(List.ofFn x).length) s w p blank m t :=
    by simpa using run
  obtain ⟨M, hm, _⟩ := execute (o := some i) wide len h slot hw hb ht
  exact ⟨_, M, hm, by simpa [answer] using correct, True.intro⟩

end Close.Port
