import Submission.Close.MeterTrace
import Submission.Close.Port

namespace Close.Meter
open Boost.RAM EndStatement Close.Native

variable {P : List Instr} {pc B H W t T : ℕ} {s : State} {ws : List ℤ} {p : Cmd}

theorem start (H : ℕ) (ws : List ℤ) (W : ℕ) (a : At P 0 entry) :
    Track P H 0 (loadWords W ws) 2 (flat W (initial ws)) 2 := by
  unfold entry at a
  let m := wr (loadWords W ws) (-5) 1
  have h1 : Track P H 0 (loadWords W ws) 1 m 1 := by
    apply Track.one
    intro f h
    rw [Safe, check, a.left.get]
    exact ⟨by simp [dynamic, indirect],h⟩
  have h2 : Track P H 1 m 2 (flat W (initial ws)) 1 := by
    apply Track.one
    intro f h
    have ha : P.getD 1 .reject = _ := a.right.get
    rw [Safe, check, ha]
    rw [← entry_memory] at h
    exact ⟨by simp [dynamic, indirect],h⟩
  exact h1.trans h2

theorem finish (decision : Bool) (a : At P pc (halt decision pc)) (f : ℕ) (m : Memory W) :
    Safe P H (f+2) pc m := by
  cases decision with
  | false =>
    change At P pc [.accept] at a
    rw [Safe, check, a.get]
    exact ⟨by simp [dynamic, indirect],True.intro⟩
  | true =>
    change At P pc ([.bltz (rr 5) (pc+2)] ++ ([.reject] ++ [.accept])) at a
    have reject : P.getD (pc+1) .reject = .reject := a.right.left.get
    have accept : P.getD (pc+2) .reject = .accept := a.right.right.get
    rw [Safe, check, a.left.get]
    refine ⟨by simp [dynamic, indirect],?_⟩
    change check P _ (f+1) (if (m (rr 5)).toInt < 0 then pc+2 else pc+1) m
    split
    · rw [check, accept]
      exact ⟨by simp [dynamic, indirect],True.intro⟩
    · rw [check, reject]
      exact ⟨by simp [dynamic, indirect],True.intro⟩

theorem confined (decision : Bool) (run : Trace B H p (initial ws) s t)
    (hw : 0 < W) (hb : B < 2^(W-1)) (hone : 1 ≤ B) (hsp : H ≤ B) (time : t+4 ≤ T) :
    TouchesOnly (program decision p) H T 0 (loadWords W ws) := by
  have a : At (program decision p) 0 (program decision p) := ⟨[], [], rfl, by simp⟩
  unfold program at a
  have hp : At (program decision p) 2 (p.code 2) := a.right.left
  have hf := a.right.right
  rw [Nat.zero_add, Cmd.length] at hf
  have endAt : At (program decision p) (2+p.span) (halt decision (2+p.span)) := hf
  have boot := start H ws W a.left
  obtain ⟨c,hc,go⟩ := boot.trans (trace run hw hb hone hsp hp)
  have ht : c + (T-c-2+2) = T := by omega
  apply all_addresses
  rw [← ht]
  exact go _ (finish decision endAt (T-c-2) _)

open Word3.Ram

theorem footprint {a b n size w f : ℕ} {xs : List ℤ} {m : Store} {c : Code} {o : Option ℕ}
    (wide : (w : ℤ) < 2^f) (len : xs.length = a*n+b)
    (run : Run (Port.tape n xs) (1+xs.length) size w c Port.blank m t)
    (slot : Port.valid size o)
    (hw : 0 < W) (hb : Port.bound a b n xs size w < 2^(W-1))
    (ht : Port.time a b c o f t ≤ T) :
    TouchesOnly (Port.native a b c o) (Port.peak xs size) T 0
      (loadWords W ((n:ℤ)::xs)) := by
  obtain ⟨z,tr,_,_,_⟩ := Port.connect wide len run slot
  exact confined o.isSome tr hw hb (by unfold Port.bound; omega)
    (by unfold Port.bound; omega) ht

end Close.Meter
