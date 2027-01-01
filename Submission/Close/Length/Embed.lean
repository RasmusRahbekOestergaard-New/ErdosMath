import Submission.Close.Length.Resident

/-! The physical engine runs on the state of its caller, with reads
of projected colors at the requested positions. There is no charge
for an idealized query standing in for the contraction. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Color Close.Outer.Tables Word3.Rank Finset
namespace Length
open Close.Physical Close.Join Close.Join.Sheet
open Close.Tensor.Transform

variable {p q d τ k r : ℕ} [Fact p.Prime]

variable {a l J g y c u v z : ℕ}
open Close.Space

variable {T G : Type} [AddCommGroup T] [AddCommGroup G] [Fintype T] [Fintype G]
    (μ : Motion G T (Space.Boxes (Space.multiplicity p a)) Plane)
    (b : Space.Design T p a) (gen : ℕ → AddSubgroup G)

def Kernel (l k J g u v z : ℕ) :=
  ∀ {X : Type} {C : Context X} {m : X → ℕ},
    ∀ L : (x : X) → PackedGrid (m x*k) l (anchor p a) (inner p a) (Space.low p a)
        (front p a) (tail p a),
      Width C m → Ready C (fun x => m x*k) L →
      Paid C (fun x => Dispatch.space (b.book μ gen l J) (tail p a) p (fDim a l)
        (tDim a l) k (u^k) (v^k) (z^k) (m x))
        (fun x => Dispatch.time (b.book μ gen l J) (tail p a) p (fDim a l)
          (tDim a l) g k (u^k) (v^k) (z^k) (m x))
        (M := size (Upper p a l) (Lower p a l) (fun x => m x*k))
        (fun x => Marking.answerAt (L x))

theorem embed (ha : 0 < a) (hl : 0 < l) (hk : 0 < k) (hy : 0 < y)
    (big : 1000000 ≤ p.log2) (layers : Layers p a J) (alphabet : Design.Alphabet p a l)
    (min : base p (a*l) ≤ r) (cost : b.speed μ gen l J g y u v z ≤ r)
    (source : Kernel μ b gen l k J g u v z) :
    ∃ M : Engine p (a*l) (Upper p a l) (Lower p a l), M.price = r := by
  let F : Format p (a*l) (Upper p a l) (Lower p a l) := format ha hl
  let A := allocation μ b l (u^k) (v^k) (z^k)
  refine ⟨⟨F,k,hk,A,r,min,?_⟩,rfl⟩
  intro X C m w
  have d := w.right k
  refine ⟨valid d min,d,d.right _,fun _ => F.storage _,?_⟩
  intro Y B π e t h
  have z' := source (fun y => (t y).paint (colors p a l)) (w.pull e)
    (Ink.palette (colors p a l) h)
  have j : Pay B (raw p (a*l) r (fun y => m (π y)*k)) A
      (M := size (Upper p a l) (Lower p a l) (fun y => m (π y)*k))
      (fun y => Marking.answerAt ((t y).paint (colors p a l))) := by
    refine pass_clock z' (d.pull e)
      (fun _ => resident μ b gen ha hl big layers alphabet _ _ _ _ _) (width μ b l) ?_
    intro y'
    exact Count.time_le (b.book μ gen l J) (Fact.out : p.Prime).pos hy cost
      (m (π y')) k (tail p a)
  exact j.replace fun y i => Ink.output_eq (colors p a l) (t y) i

theorem kernel_at (hj : 0 < J) (hc : 0 < c) (hg : 0 < g) (hk : 0 < k)
    {s : ℕ}
    (t : Search.Exact (Search.core ((b.plane μ).mark μ gen) l J g hc (mainEval p a l))
      k (b.coreRate μ gen l J g hc s ^ k))
    (f : Search.ScoreAt (b.book μ gen l J) (arrays p a l).frontRule (b.fRate μ gen l J s) k)
    (z : Search.ScoreAt (b.book μ gen l J) (arrays p a l).tailRule (b.tRate μ gen l J s) k) :
    Kernel μ b gen l k J g (b.raw μ gen l J g hc s) (b.first μ gen l J s) (b.last μ gen l J s) := by
  let M := (b.plane μ).mark μ gen
  obtain ⟨hr,hb,Q,val⟩ := Search.main_table M l J g hc (mainEval p a l) (tailEval p a l) hk t
  intro X C m L w ready
  exact Dispatch.run (b.book μ gen l J) (arrays p a l) M
    ((b.plane μ).packed_exact μ gen J l) (Score.measured (b.plane μ) μ gen hj l)
    hj hc hg val hr hb (Search.score_forms _ _ hk f) (Search.score_forms _ _ hk z) w ready

theorem compile (ha : 0 < a) (hl : 0 < l) (hy : 0 < y)
    (big : 1000000 ≤ p.log2) (layers : Layers p a J) (alphabet : Design.Alphabet p a l)
    (hj : 0 < J) (hc : 0 < c) (hg : 0 < g) (s : ℕ) :
    ∃ M : Engine p (a*l) (Upper p a l) (Lower p a l),
      M.price = max (base p (a*l)) (b.price μ gen l J g y hc s) := by
  have t : Search.Short (Search.core ((b.plane μ).mark μ gen) l J g hc (mainEval p a l))
      (b.coreRate μ gen l J g hc s) :=
    Search.valid _ (Search.plain_short _ _ _ _ _ _) s
  have f : Search.Scores (b.book μ gen l J) (arrays p a l).frontRule (b.fRate μ gen l J s) :=
    Search.tried_scores _ _ _
  have z : Search.Scores (b.book μ gen l J) (arrays p a l).tailRule (b.tRate μ gen l J s) :=
    Search.tried_scores _ _ _
  obtain ⟨k,hk,rep,front,last⟩ := (t.period.and (f.period.and z.period)).obtain_one
  exact embed μ b gen ha hl hk hy big layers alphabet (le_max_left _ _)
    (le_max_right _ _) (kernel_at μ b gen hj hc hg hk rep front last)

end Length
end Close.Outer
