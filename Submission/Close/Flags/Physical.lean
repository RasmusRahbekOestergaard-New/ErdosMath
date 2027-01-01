import Submission.Close.Flags.Select
import Submission.Close.Count.Letters
import Mathlib.Tactic.DeriveFintype

/-! Choose the same flag for all five weighted sums. Each
exceptional batch uses the neutral displacement, with credit zero.
Counting the unfiltered right records separately lets the source
histogram help on the three post-screening costs. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Flags
open Close.Output BOne.Flag Finset
open Close.Physical Close.Count
open scoped Classical

inductive Kind where
  | holes | views | qualified | coincident | joint
  deriving DecidableEq

instance : Fintype Kind := ⟨{.holes,.views,.qualified,.coincident,.joint},by intro x; cases x <;> simp⟩

open Kind
variable {P A E U T I Q : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    [Fintype I] [Fintype Q] (B : Board P A E U T I Q)
variable {V : Type} [AddCommGroup V] [Fintype V] [AddCommGroup T] [Fintype T] [AddCommGroup Q]
    {J : ℕ} (μ : Motion (Grid V J) T I Q)
variable [Fintype P] [Fintype A] [Fintype E] [Fintype U]

def name (t : B.Mode (Grid V J)) : Grid V J :=
  match t with
  | .inl b => b.1
  | .inr _ => 0

def charge (gen : ℕ → AddSubgroup (Grid V J)) :
    Kind → B.Mode (Grid V J) → ℕ
  | holes => missingCount (B.Side μ)
  | views => missingCount (B.Sight μ)
  | qualified => viewWeight (B.total μ gen J)
  | coincident => hitWeight (B.total μ gen J) true
  | joint => hitWeight (B.total μ gen J) false

def raw (i : Kind) := charge B μ (fun _ => ⊥) i
def sum (i : Kind) := ∑ t, raw B μ i t

theorem independent (gen : ℕ → AddSubgroup (Grid V J)) (i : Kind) (t : B.Mode (Grid V J)) :
    charge B μ gen i t = raw B μ i t := by
  cases i <;> simp only [raw,charge,viewWeight,hitWeight,localTest,Close.Physical.Frame.src,Close.Physical.Frame.dst,Board.total,Board.real]

theorem stages (gen : ℕ → AddSubgroup (Grid V J)) (t : B.Mode (Grid V J)) :
    ((B.total μ gen J).stage t).val = Close.Color.level gen J (name B t) := by
  cases t with
  | inl b => rfl
  | inr x => change 0 = Close.Color.level gen J 0; simp

theorem prices (gen : ℕ → AddSubgroup (Grid V J)) (i : Kind) :
    sumWeight (B.total μ gen J) (charge B μ gen i) (Fintype.card V) =
    price J (raw B μ i) (name B) gen := by
  refine sum_congr rfl fun t _ => ?_
  rw [independent,stages]

def Good (gen : ℕ → AddSubgroup (Grid V J)) :=
  Growth gen J (Fintype.card V) ∧ ∀ i,
    sumWeight (B.total μ gen J) (charge B μ gen i) (Fintype.card V) ≤ 5*((J+2)*sum B μ i)

theorem exists_good (K : Type) [Field K] [Module K V] (hv : 3 ≤ Fintype.card V) (hj : 0 < J) :
    ∃ gen, Good B μ gen := by
  letI : Nonempty Kind := ⟨holes⟩
  obtain ⟨gen,step,h⟩ := choose K hv hj (raw B μ) (name B)
  refine ⟨gen,step,fun i => ?_⟩
  rw [prices]
  have e : Fintype.card Kind = 5 := by decide
  exact (h i).trans_eq (by rw [e]; rfl)

end Close.Flags
