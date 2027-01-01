import Submission.Close.Search.Periods

/-! A bounded search always returns a realizable base from a
realizable starting point. It eventually meets any realizable integer
base, even though testing non-existence is unnecessary. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Close.Search
open Word3 Finset

variable {A O B : Type} [Fintype A] [Fintype O] [Fintype B]
    [Encodable A] [Encodable O] [Encodable B] (T : A → O → B → ℚ)

def probe (s : ℕ) := trial T (Nat.unpair s).1 (Nat.unpair s).2

def refineBase (init : ℕ) : ℕ → ℕ
  | 0 => init
  | i+1 => if probe T i then min (Nat.unpair i).1 (refineBase init i) else refineBase init i

theorem decreases (init : ℕ) : Antitone (refineBase T init) := by
  refine antitone_nat_of_succ_le (fun i => ?_)
  rw [refineBase]
  split
  · exact min_le_right _ _
  · exact le_rfl

theorem realizes {init : ℕ} (h : Short T init) (s : ℕ) : Short T (refineBase T init s) := by
  induction s with
  | zero => exact h
  | succ i ih =>
    rw [refineBase]
    split
    · rename_i e
      have a := (succeeds T (Nat.unpair i).1).mpr ⟨(Nat.unpair i).2,e⟩
      rcases le_total (Nat.unpair i).1 (refineBase T init i) with l | l
      · rwa [min_eq_left l]
      · rwa [min_eq_right l]
    · exact ih

theorem eventually (init : ℕ) {r : ℕ} (h : Short T r) :
    ∃ s, ∀ n ≥ s, refineBase T init n ≤ r := by
  obtain ⟨j,e⟩ := (succeeds T r).mp h
  refine ⟨Nat.pair r j + 1,fun n hn => (decreases T init hn).trans ?_⟩
  rw [refineBase]
  have pass : probe T (Nat.pair r j) = true := by
    simpa only [probe,Nat.unpair_pair] using e
  rw [if_pos pass,Nat.unpair_pair]
  exact min_le_left _ _

section Abstract
variable {A' O' B' : Type} [Fintype A'] [Fintype O'] [Fintype B'] (T' : A' → O' → B' → ℚ)

noncomputable def best (base steps : ℕ) :=
  letI := finiteCode A'
  letI := finiteCode O'
  letI := finiteCode B'
  refineBase T' base steps

theorem valid {r : ℕ} (h : Short T' r) (steps : ℕ) : Short T' (best T' r steps) := by
  letI := finiteCode A'
  letI := finiteCode O'
  letI := finiteCode B'
  exact realizes T' h steps

theorem complete (base : ℕ) {r : ℕ} (h : Short T' r) :
    ∃ s, ∀ n ≥ s, best T' base n ≤ r := by
  letI := finiteCode A'
  letI := finiteCode O'
  letI := finiteCode B'
  exact eventually T' base h

end Abstract
end Close.Search
