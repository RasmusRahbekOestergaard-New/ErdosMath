import Submission.Close.Shape.Extract
import Submission.Close.Submission.Time

/-! All five prices refer to coefficient tensors over the rationals,
before integer denominator clearing. An independent power is allowed
for every comparison. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Shape
open Close.Color Close.Space Close.Construction Fintype
open Close.Tensor.Transform

variable {p a l : ℕ} [Fact p.Prime]
open OAI.LinearAlgebra.SpectralBooks

variable (B : Block p a)

abbrev main (l : ℕ) :=
  Search.core ((B.design.plane B.move).mark B.move B.chain) l height (l*boundary)
    (Design.span_pos p a l) (mainEval p a l)

abbrev first (l : ℕ) (b : Bool) :=
  Search.score (B.design.book B.move B.chain l height) (arrays p a l).frontRule b

abbrev last (l : ℕ) (b : Bool) :=
  Search.score (B.design.book B.move B.chain l height) (arrays p a l).tailRule b

def Ranks (l : ℕ) :=
  asymptoticRank (main B l) < (coreLimit p a l : ℝ) ∧
  (∀ b, asymptoticRank (first B l b) < (cap p a l : ℝ)) ∧
  (∀ b, asymptoticRank (last B l b) < (cap p a l : ℝ))

theorem powers (r : Ranks B l) : B.design.SmallPowers B.move B.chain l :=
  ⟨short r.1,fun b => short (r.2.1 b),fun b => short (r.2.2 b)⟩

theorem hits (r : Ranks B l) :
    ∃ i, ∀ j ≥ i, B.design.Verified B.move B.chain l j :=
  B.design.reaches B.move B.chain (powers B r)

end Close.Shape

namespace Race
open Close

def Installation.Ranks {κ : ℕ} (I : Installation κ) : Prop :=
  letI : Fact I.p.Prime := I.prime
  Shape.Ranks I.block I.l

theorem bound_of_ranks (h : ∀ κ, ∃ I : Installation κ, I.Ranks) :
    EndStatement.ThreeSum.SolvedInTime ((1814636116 : Rat) / 1000000000) := by
  apply bound_of_powers
  intro κ
  obtain ⟨I,v⟩ := h κ
  letI : Fact I.p.Prime := I.prime
  exact ⟨I,Shape.powers I.block v⟩

end Race
