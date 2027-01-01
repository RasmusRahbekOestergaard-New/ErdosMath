import Submission.Close.Slices.All

/-! Eliminate the abstract context of an array program. A private,
constant-size register area is obtained by quantifying over its length
before extracting the program. The chosen length is then a code literal.
This avoids a "sufficiently large n" exception. -/
namespace Close.Launch
open Word3 Word3.Ram BOne.Arrays

abbrev Env (X : Type) := X × ℕ

variable {X : Type} (n : X → ℕ) (xs : X → List ℤ) (S : X → ℕ)

def off (z : Env X) := z.2+1

def context : Context (Env X) where
  n z := n z.1 + z.2
  first := 1
  fence := off
  ready z D m :=
    D.input = Port.tape (n z.1) (xs z.1) ∧ D.length = 1+(xs z.1).length ∧
    off z + S z.1 ≤ D.words ∧ m 0 = (z.2:ℤ)
  stable := by
    intro z D m u ok keep
    exact ⟨ok.1, ok.2.1, ok.2.2.1, (keep 0 (.inl (by decide))).trans ok.2.2.2⟩

theorem offset_read : NatFast (context n xs S) off := by
  have reg : NatFast (context n xs S) Prod.snd := by
    refine NatFast.reg _ 0 (by change 0 < (1:ℕ); decide) (fun {_ _ _} ok => ok.2.2.2) ⟨1, ?_⟩
    intro z
    change z.2 ≤ (n z.1 + z.2+2)^1
    rw [pow_one]
    omega
  exact reg.add (NatFast.const _ 1)

theorem room : Fill.Free (context n xs S) off (S ∘ Prod.fst) := by
  constructor
  · intro z D m ok
    exact ⟨le_rfl, ok.2.2.1⟩
  · intro z D m y ok keep
    exact ⟨ok.1, ok.2.1, ok.2.2.1,
      (keep 0 (.inl (Nat.succ_pos _))).trans ok.2.2.2⟩

theorem size_bound : Bound n n := ⟨1, fun x => by rw [pow_one]; omega⟩

theorem common (u w : ℕ) (hs : Bound n S) :
    ∃ e, ∀ x, u+1+S x + (n x+u+2)^w ≤ (n x+2)^e :=
  ((Bound.const n (u+1)).add hs).add ((((size_bound n).add
    (Bound.const n u)).add (Bound.const n 2)).pow w)

def allowance (n T u k : ℕ) := charge (n+u) T k + 17

variable {N T : X → ℕ} {f : (x : X) → Fin (N x) → ℤ}

/-- This is a fixed program and a fixed offset for an entire family,
including all input lengths below the program's temporary register count. -/
theorem source (hs : Bound n S)
    (job : Paid (context n xs S) (S ∘ Prod.fst) (T ∘ Prod.fst)
      (M := N ∘ Prod.fst) (fun z => f z.1)) :
    ∃ (p : Code) (u e k : ℕ), ∀ x,
      ∃ m t, Run (Port.tape (n x) (xs x)) (1+(xs x).length)
          (u+1+S x) ((n x+2)^e) p Port.blank m t ∧
        t ≤ allowance (n x) (T x) u k ∧ Fill.Installed m (u+1) (f x) := by
  obtain ⟨p,u,w,k,cmd⟩ := job.code.at_base (offset_read n xs S) (room n xs S)
  obtain ⟨e,he⟩ := common n S u w hs
  refine ⟨.seq (.atom (.const 0 (u:ℤ))) p,u,e,k,?_⟩
  intro x
  let D : Device := ⟨Port.tape (n x) (xs x), 1+(xs x).length, u+1+S x, (n x+2)^e⟩
  let m := Ram.set Port.blank 0 (u:ℤ)
  have bound := he x
  have first : Run D.input D.length D.words D.limit (.atom (.const 0 (u:ℤ)))
      Port.blank m 16 :=
    Kron.run_const (by change 0 < u+1+S x; omega)
      (by change (u:ℤ).natAbs ≤ (n x+2)^e; omega)
  have fit : Fits D.limit m := first.safe (fun _ => Nat.zero_le _)
  have ready : (context n xs S).ready (x,u) D m := ⟨rfl,rfl,le_rfl,rfl⟩
  have init : Init (context n xs S) (x,u) D m u w :=
    ⟨ready, Nat.le_succ _, Nat.le_add_right _ _, by change u+1+S x ≤ (n x+2)^e; omega,
      by change (n x+u+2)^w ≤ (n x+2)^e; omega, fit⟩
  obtain ⟨y,t,run,clock,_,_,out⟩ := cmd init
  change t ≤ charge (n x+u) (T x) k at clock
  exact ⟨y,_, .seq first run, by unfold allowance; omega, out⟩

end Close.Launch
