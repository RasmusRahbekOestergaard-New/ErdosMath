import Submission.Close.Count.Time

/-! Translate an integer comparison on one alphabet to the original
word model. This is a table-valued theorem, with the word length,
time function and simultaneous space uniform in the table contents. -/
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

def speed (l J g y t f z : ℕ) :=
  Count.rate (d.book μ gen l J) p (fDim a l) (tDim a l) g y t f z

def Timed {p a : ℕ} [Fact p.Prime] (l k u : ℕ) (r : ℚ) :=
  ∃ (code : Launch.Binary) (C T : ℕ → ℕ), BigO C target ∧ BigO T r ∧
    ∀ x : Input p a l k u, ∃ S L, code.space x.words S ≤ C x.size ∧
      code.time x.size L ≤ T x.size ∧
      code.Computes x.size x.words S L (Marking.answerAt x.L)

theorem bound_time {t f z y N : ℕ} {α : ℝ} {q : ℚ}
    (base : Base p a l k) (hy : 0 < y)
    (work : d.speed μ gen l J g y t f z ≤ N)
    (positive : 0 ≤ α) (strict : α < (q:ℝ))
    (localBound : (N:ℝ) ≤ ((radix p a:ℝ)^l)^α)
    (fit : d.Fits μ gen l k u J g (t^k) (f^k) (z^k)) :
    Timed (p := p) (a := a) l k u q := by
  obtain ⟨code,C,hc,run⟩ := fit
  let m := slope (anchor p a) (inner p a) (low p a) (front p a) (tail p a)
    ((d.plane μ).Side μ) l
  have hq : 0 < q := by exact_mod_cast (lt_of_le_of_lt positive strict)
  obtain ⟨T,ht,le⟩ := Launch.time_bound hq positive strict (code.factor*(m+242))
    (code.power+1) 1
  refine ⟨code,C,T,hc,ht,fun x => ⟨_,_,(run x).1,?_,(run x).2⟩⟩
  have cost := Count.time_le (d.book μ gen l J) (Fact.out : p.Prime).pos hy work x.m k (tail p a)
  apply le_trans (Count.elapsed (m := m) code (depth_le x base) cost)
  apply le
  rw [Nat.cast_one,one_mul,Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg N) localBound _).trans ?_
  have e : ((radix p a:ℝ)^l)^(x.m*k) = (x.size:ℝ) := by
    rw [Sample.size,volume,sites_dim,Nat.cast_pow,← pow_mul]
  rw [← Real.rpow_mul_natCast (by positivity),mul_comm α,
    Real.rpow_natCast_mul (by positivity),e]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (le_add_of_nonneg_right (by norm_num)) positive

end Design

def internal : ℝ := 18146361135 / 10000000000
def race : ℚ := 1814636116 / 1000000000
def allowance (p a l : ℕ) := p^(1814636113500000000*a*l)

theorem margin : 0 ≤ internal ∧ internal < (race:ℝ) := by norm_num [internal,race]

theorem allocation (p a l : ℕ) :
    (allowance p a l : ℝ) = ((radix p a:ℝ)^l)^internal := by
  rw [allowance,radix,Nat.cast_pow,Nat.cast_pow,← pow_mul,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg p),← Real.rpow_natCast]
  congr 1
  unfold internal
  push_cast
  ring

end Close.Space
