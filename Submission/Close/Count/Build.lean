import Submission.Close.Count.Official
import Submission.Close.Search.Optimize

/-! A total offline construction. Each fixed evaluation of the
five bounded searches gives a table program and a word/time bound.
The separate integer test for the target exponent is left visible. -/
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

abbrev PairFreq (p a l : ℕ) :=
  (Fin l → Frequencies p (376826833937000000*a)) ×
    (Fin l → Frequencies p (247186875806000000*a))

abbrev LastFreq (p a l : ℕ) := Fin l → Frequencies p (129639958131000000*a)

def mainEval (p a l : ℕ) [NeZero p] :
    Tensor.Transform (Ax l (low p a) × Ax l (front p a)) (PairFreq p a l) :=
  ((digits p (376826833937000000*a)).power (Fin l)).pair
      ((digits p (247186875806000000*a)).power (Fin l))

def tailEval (p a l : ℕ) [NeZero p] :
    Tensor.Transform (Ax l (tail p a)) (LastFreq p a l) :=
  (digits p (129639958131000000*a)).power (Fin l)

namespace Design
variable {T G : Type} [AddCommGroup T] [AddCommGroup G] [Fintype T] [Fintype G]
    {p a l k u g c J R R₁ R₂ : ℕ} [Fact p.Prime]
    (μ : Motion G T (Boxes (multiplicity p a)) Plane)
    (d : Design T p a) (gen : ℕ → AddSubgroup G)

def coreRate (l J g : ℕ) (pos : 0 < c) (steps : ℕ) :=
  Search.coreBase ((d.plane μ).mark μ gen) l J g pos (mainEval p a l) steps

def coreBudget (l J g c r : ℕ) :=
  Search.mainBase ((d.plane μ).mark μ gen) l J g c (tail p a) (LastFreq p a l) r

def fRate (l J steps : ℕ) := Search.scoreBase (d.book μ gen l J) (arrays p a l).frontRule steps
def tRate (l J steps : ℕ) := Search.scoreBase (d.book μ gen l J) (arrays p a l).tailRule steps

def raw (l J g : ℕ) (pos : 0 < c) (s : ℕ) :=
  d.coreBudget μ gen l J g c (d.coreRate μ gen l J g pos s)
def first (l J s : ℕ) := max 2 (max (fWidth p a l J) (d.fRate μ gen l J s))
def last (l J s : ℕ) := max 2 (max (tWidth p a l J) (d.tRate μ gen l J s))

def price (l J g y : ℕ) (pos : 0 < c) (s : ℕ) :=
  d.speed μ gen l J g y (d.raw μ gen l J g pos s) (d.first μ gen l J s) (d.last μ gen l J s)

def Built (l k J g : ℕ) (pos : 0 < c) (s : ℕ) :=
  ∀ u, d.Fits μ gen l k u J g (d.raw μ gen l J g pos s ^ k)
    (d.first μ gen l J s ^ k) (d.last μ gen l J s ^ k)

def Alphabet (p a l : ℕ) [NeZero p] :=
  1 < Fintype.card (Site l (anchor p a) (inner p a) (low p a))

theorem build (big : 1000000 ≤ p.log2) (layers : Layers p a J) (base : Alphabet p a l)
    (hj : 0 < J) (hc : 0 < c) (hg : 0 < g) (s : ℕ) :
    ∃ k, 0 < k ∧ d.Built μ gen l k J g hc s := by
  obtain ⟨k,hk,w⟩ := Search.optimize (d.book μ gen l J) (arrays p a l) ((d.plane μ).mark μ gen)
    (mainEval p a l) (tailEval p a l) ((d.plane μ).packed_exact μ gen J l)
    (Score.measured (d.plane μ) μ gen hj l) hj hc hg base s
  exact ⟨k,hk,fun u => d.account μ gen big layers (Search.gt base hk) (w u)⟩

theorem runs {s y : ℕ} {hc : 0 < c} (base : Alphabet p a l)
    (hk : 0 < k) (hy : 0 < y) (run : d.Built μ gen l k J g hc s)
    {q : ℚ} {α : ℝ} (positive : 0 ≤ α) (strict : α < (q:ℝ))
    (test : (d.price μ gen l J g y hc s : ℝ) ≤ ((radix p a:ℝ)^l)^α) (u : ℕ) :
    Timed (p := p) (a := a) l k u q :=
  d.bound_time μ gen (N := d.price μ gen l J g y hc s) (Search.gt base hk) hy
    le_rfl positive strict test (run u)

theorem race_table {s y : ℕ} {hc : 0 < c} (base : Alphabet p a l)
    (hk : 0 < k) (hy : 0 < y) (run : d.Built μ gen l k J g hc s)
    (test : d.price μ gen l J g y hc s ≤ allowance p a l) (u : ℕ) :
    Timed (p := p) (a := a) l k u race :=
  d.runs μ gen base hk hy run margin.1 margin.2
    ((Nat.cast_le.mpr test).trans_eq (allocation p a l)) u

end Design
end Close.Space
