import Submission.Close.Output.Room
import Submission.Close.Count.Letters

/-! Isolate the remaining quantitative obligations for one color
table. The input length and storage are those of the actual tape.
Every numerical check is on a fixed finite object independent of the
depth of that tape. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Space
open Close.Physical Close.Physical.Nine Close.Color Close.Join Close.Join.Sheet
open Close.Choose Close.Choose.Dispatch Close.Tensor.Transform
open EndStatement
namespace Design
variable {T G : Type} [AddCommGroup T] [AddCommGroup G] [Fintype T] [Fintype G]
    {p a l k u g c J R R₁ R₂ : ℕ} [Fact p.Prime]
    (μ : Motion G T (Boxes (multiplicity p a)) Plane)
    (d : Design T p a) (gen : ℕ → AddSubgroup G)
open Close.Output

variable {s y : ℕ}

def Fees (J g y : ℕ) :=
  Count.LetterCosts ((d.plane μ).total μ gen J) p
    (247186875806000000*a) (129639958131000000*a) g y (unitLimit p a)

theorem multiplication (hp : Wide p) (base : Alphabet p a l)
    (step : Growth gen J y) (hy : 0 < y) (hc : 0 < c)
    (letters : d.letters μ l J g c y ≤ coreLimit p a l)
    (core : d.coreRate μ gen l J g hc s ≤ coreLimit p a l) :
    d.raw μ gen l J g hc s ≤ jointLimit p a l := by
  have h := cap_joint p a l
  apply le_trans (d.rank_budget μ gen step hy l g c _)
  refine max_le ((two_cap base).trans h) (max_le h (max_le ?_ ?_))
  · exact (Nat.mul_le_mul letters (tail_words p a l)).trans_eq (product_room p a l)
  · exact (Nat.mul_le_mul core (tail_nodes hp a l)).trans_eq (product_room p a l)

theorem priced (hp : Wide p) (base : Alphabet p a l) (layers : Layers p a J)
    (step : Growth gen J y) (hy : 0 < y) (hc : 0 < c)
    (fees : d.Fees μ gen J g y)
    (letters : d.letters μ l J (l*g) c y ≤ coreLimit p a l)
    (core : d.coreRate μ gen l J (l*g) hc s ≤ coreLimit p a l)
    (fr : d.fRate μ gen l J s ≤ cap p a l)
    (ta : d.tRate μ gen l J s ≤ cap p a l) :
    d.price μ gen l J (l*g) y hc s ≤ allowance p a l := by
  have one := two_cap base
  have w := widths layers l
  have bigger : cap p a l ≤ allowance p a l := by
    apply (cap_joint p a l).trans
    rw [jointLimit,allowance]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul_right _ (by omega))
  have main := (Nat.mul_le_mul_left (J^l)
    (d.multiplication μ gen hp base step hy hc letters core)).trans (layer_room layers l)
  have x := (Count.evaluate _ (Fact.out : p.Prime).pos hy fees l).trans_eq (unit_power p a l)
  exact max_le (le_trans (by decide : 1 ≤ 2) (one.trans bigger)) (max_le main
    (max_le ((max_le one (max_le w.1 fr)).trans bigger)
      (max_le ((max_le one (max_le w.2 ta)).trans bigger) x)))

include d μ gen in
theorem successful_search (hp : Wide p) (base : Alphabet p a l) (layers : Layers p a J)
    (hj : 0 < J) (step : Growth gen J y) (hy : 0 < y) (hc : 0 < c) (hg : 0 < l*g)
    (fees : d.Fees μ gen J g y)
    (letters : d.letters μ l J (l*g) c y ≤ coreLimit p a l)
    (core : d.coreRate μ gen l J (l*g) hc s ≤ coreLimit p a l)
    (fr : d.fRate μ gen l J s ≤ cap p a l)
    (ta : d.tRate μ gen l J s ≤ cap p a l) :
    ∃ k, 0 < k ∧ ∀ u, Timed (p := p) (a := a) l k u race := by
  have price := d.priced μ gen hp base layers step hy hc fees letters core fr ta
  obtain ⟨k,hk,run⟩ := d.build μ gen hp.space layers base hj hc hg s
  exact ⟨k,hk,d.race_table μ gen base hk hy run price⟩

end Design
end Close.Space
