import Submission.Close.Output.Parameters
import Submission.Close.Search.Optimize

/-! All growth, stage and packing parameters are fixed here. The
remaining physical tests are raw counts, independent of the flag.
All rank tests are for the actual compiled rational tensors. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Space
open Close.Physical Close.Flags Close.Flags.Kind Close.Output
open BOne.Flag Finset
namespace Design
variable {T : Type} [AddCommGroup T] [Fintype T]
    {p a l s : ℕ} [Fact p.Prime]
    (μ : Motion (Shift p a) T (Boxes (multiplicity p a)) Plane) (d : Design T p a)
    (gen : ℕ → AddSubgroup (Shift p a))

def frame := (d.plane μ).total μ gen height

def Good :=
  Growth gen height (Fintype.card (Strip p a)) ∧
    d.Fees μ gen height boundary (Fintype.card (Strip p a))

theorem select (hp : Wide p) (ha : 0 < a) (counts : d.Counts μ boundary) :
    ∃ gen, d.Good μ gen :=
  d.flag μ (ZMod 3) (at_least_three hp ha) height_pos hp ha (layer_fit hp ha) counts

theorem span_pos (p a l : ℕ) [Fact p.Prime] : 0 < spanWidth p a l :=
  pow_pos (Fact.out : p.Prime).pos _

def Verified (l s : ℕ) :=
  d.coreRate μ gen l height (l*boundary) (span_pos p a l) s ≤ coreLimit p a l ∧
  d.fRate μ gen l height s ≤ cap p a l ∧
  d.tRate μ gen l height s ≤ cap p a l

def SmallPowers (l : ℕ) :=
  Search.Short (Search.core ((d.plane μ).mark μ gen) l height (l*boundary)
    (span_pos p a l) (mainEval p a l)) (coreLimit p a l) ∧
  Search.Scores (d.book μ gen l height) (arrays p a l).frontRule (cap p a l) ∧
  Search.Scores (d.book μ gen l height) (arrays p a l).tailRule (cap p a l)

theorem reaches (powers : d.SmallPowers μ gen l) : ∃ i, ∀ j ≥ i, d.Verified μ gen l j :=
  Search.joint (d.book μ gen l height) (arrays p a l) ((d.plane μ).mark μ gen) (mainEval p a l) powers.1 powers.2.1 powers.2.2

theorem table (hp : Wide p) (ha : 0 < a) (hl : height ≤ l)
    (counts : d.Counts μ boundary) (good : d.Good μ gen) (test : d.Verified μ gen l s) :
    ∃ k, 0 < k ∧ ∀ u, Timed (p := p) (a := a) l k u race := by
  have lpos := height_pos.trans_le hl
  exact d.successful_search μ gen hp (alphabet p a l ha lpos) (layer_fit hp ha)
    height_pos good.1 Fintype.card_pos (span_pos p a l) (Nat.mul_pos lpos boundary_pos) good.2
    (d.letter_bound μ ha height_pos hl (layer_fit hp ha) counts (chosen_sizes hp ha))
    test.1 test.2.1 test.2.2

theorem compile (hp : Wide p) (ha : 0 < a) (hl : height ≤ l)
    (counts : d.Counts μ boundary)
    (powers : ∀ gen, d.Good μ gen → d.SmallPowers μ gen l) :
    ∃ k, 0 < k ∧ ∀ u, Timed (p := p) (a := a) l k u race := by
  obtain ⟨gen,h⟩ := d.select μ hp ha counts
  obtain ⟨i,e⟩ := d.reaches μ gen (powers gen h)
  exact d.table μ gen hp ha hl counts h (e i le_rfl)

end Design
end Close.Space
