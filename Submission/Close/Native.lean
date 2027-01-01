/- Uses the two-instruction initialization pattern of Boost.CompBoot
   by Tao He (2026), Apache-2.0. The input is an arbitrary list of words.
   No heap initialization or heap bump is emitted. -/
import Submission.Close.Compile

namespace Close.Native
open Boost Boost.RAM EndStatement

def initial (ws : List ℤ) : State where
  mem := fun j => ws.getD j 0
  reg := fun r => if r = 0 then 1 else 0
  hp := 0

def entry : List Instr := [.one (-5)] ++ [.sub (-1) (-2) (-5)]

def halt (decision : Bool) (pc : ℕ) : List Instr :=
  if decision then [.bltz (rr 5) (pc+2)] ++ ([.reject] ++ [.accept]) else [.accept]

def verdict (decision : Bool) (s : State) : Bool :=
  if decision then decide (s.reg 5 < 0) else true

def program (decision : Bool) (p : Cmd) : List Instr :=
  entry ++ (p.code 2 ++ halt decision (2+p.span))

variable {P : List Instr} {pc B H W t T : ℕ} {s : State} {ws : List ℤ} {p : Cmd}

theorem entry_memory (ws : List ℤ) (W : ℕ) :
    wr (wr (loadWords W ws) (-5) 1) (-1) (0#W - 1#W) = flat W (initial ws) := by
  have he : 0#W - 1#W = BitVec.ofInt W (-1) := (of_sub W 0 1).symm
  rw [he]
  funext addr
  match addr with
  | .ofNat j => simp [wr, loadWords, flat, pack, initial]
  | .negSucc 0 | .negSucc 1 | .negSucc 2 | .negSucc 3 | .negSucc 4 | .negSucc (_ + 5) => rfl

theorem entry_run (ws : List ℤ) (W : ℕ) (a : At P 0 entry) :
    Steps P 0 (loadWords W ws) 2 (flat W (initial ws)) 2 := by
  unfold entry at a
  let m := wr (loadWords W ws) (-5) 1
  have h1 : Steps P 0 (loadWords W ws) 1 m 1 := by
    apply Steps.one
    intro fuel
    rw [exec, a.left.get]
    rfl
  have h2 : Steps P 1 m 2 (flat W (initial ws)) 1 := by
    apply Steps.one
    intro fuel
    have ha : P.getD 1 .reject = _ := a.right.get
    rw [exec, ha]
    change exec P fuel 2 (wr m (-1) (0#W - 1#W)) = _
    rw [show wr m (-1) (0#W - 1#W) = flat W (initial ws) from entry_memory ws W]
  exact h1.trans h2

theorem halt_run (decision : Bool) (a : At P pc (halt decision pc)) (hw : 0 < W)
    (good : decision = true → (s.reg 5).natAbs < 2^(W-1)) (fuel : ℕ) :
    exec P (fuel+2) pc (flat W s) = some (verdict decision s, flat W s) := by
  cases decision with
  | false =>
    change At P pc [.accept] at a
    rw [exec, a.get]
    rfl
  | true =>
    change At P pc ([.bltz (rr 5) (pc+2)] ++ ([.reject] ++ [.accept])) at a
    have reject := a.right.left.get
    have accept := a.right.right.get
    simp only [List.length_singleton] at reject accept
    rw [exec, a.left.get]
    change exec P (fuel+1) (if (flat W s (rr 5)).toInt < 0 then pc+2 else pc+1) (flat W s) =
      some (decide (s.reg 5 < 0), flat W s)
    rw [flat_reg, signed hw (good rfl)]
    by_cases h : s.reg 5 < 0
    · rw [if_pos h, exec, accept, decide_eq_true h]
    · rw [if_neg h, exec, reject, decide_eq_false h]

/-- Actual halting in the unchanged EndStatement.exec, for every larger fuel
and word width. Both initialization steps and both terminal steps are paid. -/
theorem execute (decision : Bool) (run : Trace B H p (initial ws) s t)
    (hw : 0 < W) (hb : B < 2^(W-1)) (hone : 1 ≤ B) (hsp : H ≤ B)
    (good : decision = true → (s.reg 5).natAbs ≤ B) (time : t+4 ≤ T) :
    exec (program decision p) T 0 (loadWords W ws) =
      some (verdict decision s, flat W s) := by
  have a : At (program decision p) 0 (program decision p) := ⟨[], [], rfl, by simp⟩
  unfold program at a
  have hp : At (program decision p) 2 (p.code 2) := a.right.left
  have hf := a.right.right
  rw [Nat.zero_add, Cmd.length] at hf
  have endAt : At (program decision p) (2+p.span) (halt decision (2+p.span)) := hf
  have start := entry_run ws W a.left
  have mid := run.sim hw hb hone hsp hp
  obtain ⟨c, hc, he⟩ := start.trans mid
  have ht : c + (T-c-2+2) = T := by omega
  rw [← ht]
  exact (he _).trans (halt_run decision endAt hw (fun h => (good h).trans_lt hb) (T-c-2))

end Close.Native
