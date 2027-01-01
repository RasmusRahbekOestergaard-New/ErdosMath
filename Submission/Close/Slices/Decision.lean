import Submission.Close.Slices.Time

/-! Transfer a uniform array program to the exact decision interface.
The cost being transferred is for the entire program on the original
list, including preprocessing. This file proves no subquadratic assumption. -/
namespace Close.Launch
open Word3.Ram BOne.Arrays EndStatement

structure Instance (k : ℕ) where
  n : ℕ
  x : Fin n → ℤ
  limit : ∀ a ∈ List.ofFn x, a.natAbs ≤ n^k

namespace Instance
variable {k : ℕ}
def words (u : Instance k) := List.ofFn u.x

theorem length (u : Instance k) : u.words.length = 1*u.n+0 := by
  simp [words]

def verdict (u : Instance k) : Prop := ThreeSum.yes u.x

end Instance

/-- Control of all addressed words and the exact accept/reject condition
for every sufficiently wide official word. The same P works even when
the caller supplies extra time. -/
def Binary.Decides {k : ℕ} (P : Binary) (z : Instance k) (S T : ℕ) : Prop :=
  ∀ W, P.word * (z.n.log2+1) ≤ W → ∀ t, P.time z.n T ≤ t →
    Meter.TouchesOnly P.code (P.base z.words + S) t 0 (loadWords W ((z.n:ℤ)::z.words)) ∧
    ThreeSum.SolvedBy z.x P.code W t

namespace Instance
variable {k : ℕ}

theorem machine (S T : Instance k → ℕ) (bit : Instance k → ℤ)
    (hs : Bound n S)
    (job : Paid (context n words S) (S ∘ Prod.fst) (T ∘ Prod.fst)
      (M := fun _ => 1) (fun z _ => bit z.1))
    (correct : ∀ u, bit u ≠ 0 ↔ u.verdict)
    : ∃ P : Binary, ∀ z : Instance k, P.Decides z (S z) (T z) := by
  obtain ⟨p,u,e,j,src⟩ := source n words S (T := T) (N := fun _ => 1)
    (f := fun z _ => bit z) hs job
  obtain ⟨v,vfit⟩ := widths hs length u e
  let o := some (u+1)
  let bin : Binary := ⟨Port.native 1 0 p o,u+1,v,coefficient 1 0 p o u e j,j+2⟩
  refine ⟨bin,?_⟩
  intro z W width t ht
  obtain ⟨m,f,run,cost,out⟩ := src z
  have wide := Words.wide (show (z.n+2)^e ≤ Words.budget z.n e from le_rfl)
  have paid := (clock_le 1 0 p o u e j z.n (T z) f cost).trans ht
  obtain ⟨hw,hb⟩ := vfit z W width
  have hl : 1 ≤ S z := job.large (z,u)
  have hv : Port.valid (u+1+S z) o := by change u+1 < u+1+S z; omega
  constructor
  · have eq : bin.base z.words + S z = Port.peak z.words (u+1+S z) := by
      change 1+z.words.length+(u+1)+S z = 1+z.words.length+(u+1+S z)
      omega
    rw [eq]
    exact Meter.footprint wide z.length run hv hw hb paid
  obtain ⟨M,done,_⟩ := Port.execute wide z.length run hv hw hb paid
  have eq : m (u+1) = bit z := out (0 : Fin 1)
  refine ⟨_,M,done,?_,True.intro⟩
  change Port.answer m (some (u+1)) = true ↔ z.verdict
  rw [Port.answer,decide_eq_true_eq,eq,correct]

theorem result (S T : Instance k → ℕ) (bit : Instance k → ℤ)
    (hs : Bound n S)
    (job : Paid (context n words S) (S ∘ Prod.fst) (T ∘ Prod.fst)
      (M := fun _ => 1) (fun z _ => bit z.1))
    (correct : ∀ u, bit u ≠ 0 ↔ u.verdict)
    {a : ℝ} {r : ℚ} (hr : 0 < r) (ha : 0 ≤ a) (lt : a < (r:ℝ))
    (C : ℕ) (ht : ∀ u, (T u : ℝ) ≤ C * ((u.n:ℝ)+2)^a) :
    ∃ (P : List EndStatement.Instr) (v : ℕ) (time : ℕ → ℕ), BigO time r ∧
      ∀ (u : Instance k) W, v*(u.n.log2+1) ≤ W →
        ThreeSum.SolvedBy u.x P W (time u.n) := by
  obtain ⟨P,verified⟩ := machine S T bit hs job correct
  obtain ⟨time,bigo,enough⟩ := time_bound hr ha lt P.factor P.power C
  exact ⟨P.code,P.word,time,bigo,fun z W width =>
    (verified z W width _ (enough _ _ (ht z))).2⟩

theorem transfer {r : ℚ} (hr : 0 < r)
    (make : ∀ k : ℕ, ∃ (S T : Instance k → ℕ) (bit : Instance k → ℤ)
      (a : ℝ) (C : ℕ), Bound n S ∧
      Paid (context n words S) (S ∘ Prod.fst) (T ∘ Prod.fst)
        (M := fun _ => 1) (fun z _ => bit z.1) ∧
      (∀ u, bit u ≠ 0 ↔ u.verdict) ∧ 0 ≤ a ∧ a < (r:ℝ) ∧
      ∀ u, (T u : ℝ) ≤ C*((u.n:ℝ)+2)^a) :
    ThreeSum.SolvedInTime r := by
  intro κ
  obtain ⟨S,T,bit,a,C,hs,job,correct,ha,hlt,ht⟩ := make κ
  obtain ⟨P,v,time,bigo,solves⟩ := result S T bit hs job correct hr ha hlt C ht
  exact ⟨P,v,time,bigo,fun n x h W w => solves ⟨n,x,h⟩ W w⟩

end Instance
end Close.Launch
