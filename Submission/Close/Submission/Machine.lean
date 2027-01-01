import Submission.Close.Length.Decision
import Submission.Close.Length.Physical

/-! End-to-end machine for the official single-array 3SUM problem.
A search step is an offline parameter and may be zero. The machine
cost always uses the price of the decompositions actually returned. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Race
open Close Close.Outer Close.Launch Close.Construction
open EndStatement

variable {κ : ℕ}

structure Installation (κ : ℕ) where
  p : ℕ
  prime : Fact p.Prime
  wide : Length.Wide p (Digit.power κ)
  a : ℕ
  l : ℕ
  large : Space.height ≤ l
  block : @Block p a prime

theorem install (κ P A : ℕ) {l : ℕ} (hl : Space.height ≤ l) :
    ∃ I : Installation κ, P ≤ I.p ∧ A ≤ I.a ∧ I.l = l := by
  obtain ⟨p,hp,w,h,a,ha,⟨b⟩⟩ := Length.field (Digit.power_pos κ) P A
  exact ⟨⟨p,h,w,a,l,hl,b⟩,hp,ha,rfl⟩

namespace Installation
variable (I : Installation κ)

def price (s : ℕ) :=
  letI : Fact I.p.Prime := I.prime
  max (Length.base I.p (I.a*I.l)) (Length.actual I.block I.l s)

def clock (s k n : ℕ) :=
  letI : Fact I.p.Prime := I.prime
  Length.ticks I.p (I.a*I.l) k (I.price s) (Digit.power κ) n

def memory (k c n : ℕ) :=
  c * Length.room I.p (I.a*I.l) (Length.depth I.p (I.a*I.l) k n)

theorem machine (s : ℕ) :
    ∃ k c : ℕ, 0 < k ∧ ∃ P : Binary, ∀ u : Instance κ,
      P.Decides u (I.memory k c u.n) (I.clock s k u.n) := by
  letI : Fact I.p.Prime := I.prime
  obtain ⟨M,h⟩ := Length.engine I.block I.large s
  obtain ⟨P,v⟩ := Instance.machine M.capacity (fun z => M.budget κ z.n)
    (Length.verdict I.p (I.a*I.l) M.stride) (M.polynomial κ) (M.execute I.wide)
    (Length.correct I.wide M.large M.pos)
  refine ⟨M.stride,M.arrays,M.pos,P,?_⟩
  intro u
  have hv := v u
  unfold Length.Engine.budget at hv
  rw [h] at hv
  exact hv

theorem official (s : ℕ) :
    ∃ k c : ℕ, 0 < k ∧ ∃ P : Binary, ∀ n (x : ThreeSum.Instance n),
      (∀ a ∈ ThreeSum.input x, a.natAbs ≤ n^κ) →
      ∀ W ≥ P.word * (n.log2+1), ∀ t ≥ P.time n (I.clock s k n),
        Meter.TouchesOnly P.code (P.base (ThreeSum.input x) + I.memory k c n)
          t 0 (loadWords W ((n:ℤ)::ThreeSum.input x)) ∧
        ThreeSum.SolvedBy x P.code W t := by
  obtain ⟨k,c,hk,P,v⟩ := I.machine s
  exact ⟨k,c,hk,P,fun n x h => v ⟨n,x,h⟩⟩

end Installation

/-- No numerical rank threshold is used to obtain this program. -/
theorem ram (κ P A s : ℕ) :
    ∃ I : Installation κ, P ≤ I.p ∧ A ≤ I.a ∧
      ∃ k c : ℕ, 0 < k ∧ ∃ bin : Binary,
        ∀ n (x : ThreeSum.Instance n), (∀ a ∈ ThreeSum.input x, a.natAbs ≤ n^κ) →
        ∀ W ≥ bin.word * (n.log2+1), ∀ t ≥ bin.time n (I.clock s k n),
          Meter.TouchesOnly bin.code (bin.base (ThreeSum.input x) + I.memory k c n)
            t 0 (loadWords W ((n:ℤ)::ThreeSum.input x)) ∧
          ThreeSum.SolvedBy x bin.code W t := by
  obtain ⟨I,hp,ha,_⟩ := install κ P A (l := Space.height) le_rfl
  exact ⟨I,hp,ha,I.official s⟩

end Race
