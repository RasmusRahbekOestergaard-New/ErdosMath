import Submission.Close.MeterRun
import Submission.Close.Slices.Budget

namespace Close.Launch
open Word3 Word3.Ram BOne.Arrays EndStatement

/-- All of these fields are constant over the entire family of inputs. -/
structure Binary where
  code : List EndStatement.Instr
  offset : ℕ
  word : ℕ
  factor : ℕ
  power : ℕ

namespace Binary

def time (p : Binary) (n T : ℕ) := envelope p.factor p.power n T
def base (p : Binary) (xs : List ℤ) := 1 + xs.length + p.offset
def space (p : Binary) (xs : List ℤ) (S : ℕ) := 3*p.code.length + (p.base xs + S)

def Computes (p : Binary) (n : ℕ) (xs : List ℤ) (S T : ℕ) {N : ℕ} (f : Fin N → ℤ) :=
  N ≤ S ∧
  ∀ W, p.word * (n.log2+1) ≤ W → ∀ t, p.time n T ≤ t →
    Meter.TouchesOnly p.code (p.base xs + S) t 0 (loadWords W ((n:ℤ)::xs)) ∧
    ∃ m, exec p.code t 0 (loadWords W ((n:ℤ)::xs)) = some (true,m) ∧
      ∀ i : Fin N, (m (p.base xs + i.val : ℕ)).toInt = f i

theorem memory (p : Binary) (xs : List ℤ) (S : ℕ) :
    (Meter.windows p.code (p.base xs + S)).length ≤ p.space xs S :=
  Meter.windows_length _ _

end Binary

variable {X : Type} {n S T N : X → ℕ} {xs : X → List ℤ} {a b : ℕ}
  {f : (x : X) → Fin (N x) → ℤ}

theorem realize (hs : Bound n S) (len : ∀ x, (xs x).length = a*n x+b)
    (job : Paid (context n xs S) (S ∘ Prod.fst) (T ∘ Prod.fst)
      (M := N ∘ Prod.fst) (fun z => f z.1)) :
    ∃ p : Binary, ∀ x, p.Computes (n x) (xs x) (S x) (T x) (f x) := by
  obtain ⟨p,u,e,k,src⟩ := source n xs S (f := f) hs job
  obtain ⟨v,width⟩ := widths hs len u e
  let bin : Binary := ⟨Port.native a b p none,u+1,v,coefficient a b p none u e k,k+2⟩
  refine ⟨bin,fun x => ⟨job.large (x,u),?_⟩⟩
  intro W hW t ht
  obtain ⟨hw,hb⟩ := width x W hW
  obtain ⟨m,j,run,hj,result⟩ := src x
  have wide := Words.wide (show (n x+2)^e ≤ Words.budget (n x) e from le_rfl)
  have paid := (clock_le a b p none u e k (n x) (T x) j hj).trans ht
  have inside : Port.valid (u+1+S x) none := True.intro
  have mem := Meter.footprint wide (len x) run inside hw hb paid
  obtain ⟨out,done,all⟩ := Port.execute wide (len x) run inside hw hb paid
  refine ⟨?_,out,done,?_⟩
  · have eq : bin.base (xs x) + S x = Port.peak (xs x) (u+1+S x) := by
      change 1+(xs x).length+(u+1)+S x = 1+(xs x).length+(u+1+S x)
      omega
    rw [eq]
    exact mem
  · intro i
    have hl : N x ≤ S x := job.large (x,u)
    have cut := all (u+1+i.val) (by omega)
    change (out (1+(xs x).length+(u+1)+i.val : ℕ)).toInt = f x i
    rw [Nat.add_assoc (1+(xs x).length),cut]
    exact result i

end Close.Launch
