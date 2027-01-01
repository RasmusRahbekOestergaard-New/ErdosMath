/- The instruction cases below follow EndStatement.exec, copyright (c) 2026
Anthropic, PBC. Apache-2.0. The access predicate records both the source and
destination addresses, including the extra address of load and store. -/
import Submission.Close.Trace

namespace Close.Meter
open Boost.RAM EndStatement

def literal : Instr → List ℤ
  | .one i | .bltz i _ => [i]
  | .add i j k | .sub i j k | .mul i j k => [i,j,k]
  | .load i j | .store i j => [i,j]
  | .accept | .reject => []

def indirect {W : ℕ} (m : Memory W) : Instr → List ℤ
  | .load _ j => [(m j).toInt]
  | .store i _ => [(m i).toInt]
  | _ => []

def windows (P : List Instr) (H : ℕ) : List ℤ :=
  P.flatMap literal ++ (List.range H).map (fun i : ℕ => (i:ℤ))

theorem windows_length (P : List Instr) (H : ℕ) :
    (windows P H).length ≤ 3*P.length+H := by
  have h : (P.flatMap literal).length ≤ 3*P.length := by
    induction P with
    | nil => simp
    | cons x xs ih =>
      have h : (literal x).length ≤ 3 := by cases x <;> simp [literal]
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  simpa [windows] using Nat.add_le_add_right h H

variable {P : List Instr} {H W pc t : ℕ} {m : Memory W}

def check (P : List Instr) (test : Instr → Memory W → Prop) : ℕ → ℕ → Memory W → Prop
  | 0, _, _ => True
  | t+1, pc, m =>
    let write (i : ℤ) (v : BitVec W) := check P test t (pc+1) (wr m i v)
    test (P.getD pc .reject) m ∧
    match P.getD pc .reject with
    | .one i => write i 1
    | .add i j k => write i (m j + m k)
    | .sub i j k => write i (m j - m k)
    | .mul i j k => write i (m j * m k)
    | .load i j => write i (m (m j).toInt)
    | .store i j => write (m i).toInt (m j)
    | .bltz i l => check P test t (if (m i).toInt < 0 then l else pc+1) m
    | .reject | .accept => True

def dynamic (H : ℕ) (i : Instr) (m : Memory W) : Prop :=
  ∀ j ∈ indirect m i, ∃ d : ℕ, d < H ∧ j = (d:ℤ)

def Safe (P : List Instr) (H t pc : ℕ) (m : Memory W) :=
  check P (dynamic H) t pc m

def TouchesOnly (P : List Instr) (H t pc : ℕ) (m : Memory W) :=
  check P (fun i m => ∀ j ∈ literal i ++ indirect m i, j ∈ windows P H) t pc m

private theorem literal_ok (P : List Instr) (pc : ℕ) (j : ℤ)
    (hj : j ∈ literal (P.getD pc .reject)) : j ∈ P.flatMap literal := by
  by_cases h : pc < P.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h] at hj
    exact List.mem_flatMap.mpr ⟨P[pc], List.getElem_mem h, hj⟩
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h), literal] at hj

theorem all_addresses (h : Safe P H t pc m) : TouchesOnly P H t pc m := by
  unfold Safe at h
  unfold TouchesOnly
  induction t generalizing pc m with
  | zero => exact True.intro
  | succ t ih =>
    rw [check] at h ⊢
    refine ⟨?_, ?_⟩
    · intro j hj
      unfold windows
      rcases List.mem_append.mp hj with l | r
      · exact List.mem_append.mpr (.inl (literal_ok P pc j l))
      · obtain ⟨d,hd,rfl⟩ := h.1 j r
        apply List.mem_append.mpr; right; exact List.mem_map_of_mem (f := fun n : ℕ => (n:ℤ)) (List.mem_range.mpr hd)
    · have hn := h.2
      cases hp : P.getD pc .reject <;> rw [hp] at hn <;> first | exact ih hn | exact True.intro

end Close.Meter
