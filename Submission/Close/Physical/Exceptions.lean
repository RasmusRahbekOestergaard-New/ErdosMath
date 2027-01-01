import Submission.Close.Physical.Represent

/-! An exceptional point has a single batch and a single view. This
extension is empty when the affine catalogue covers the logical keys.
It keeps correctness independent of the covering and entropy estimates. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Physical
open Close.Color Close.Join Close.Join.Sheet Face.Rows.Table Finset

def extend {D X : Type} (F : D → Type) : D ⊕ X → Type
  | .inl t => F t
  | .inr _ => Unit

instance extendedFinite {D X : Type} {F : D → Type} [∀ t, Fintype (F t)]
    (t : D ⊕ X) : Fintype (extend F t) := by
  cases t <;> simp only [extend] <;> infer_instance

instance extendedNonempty {D X : Type} {F : D → Type} [∀ t, Nonempty (F t)]
    (t : D ⊕ X) : Nonempty (extend F t) := by
  cases t <;> simp only [extend] <;> infer_instance

namespace Board
variable {P A E U T I Q : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    [Fintype I] [Fintype Q] (B : Board P A E U T I Q)
variable {G : Type} [AddCommGroup G] [AddCommGroup T] [AddCommGroup Q]
    (μ : Motion G T I Q)
variable [Fintype G] [Fintype T] [Fintype P] [Fintype A] [Fintype E] [Fintype U]
variable (gen : ℕ → AddSubgroup G) {J : ℕ}

abbrev Mode (G : Type) := Batch G T ⊕ B.Exceptions
abbrev Side (t : B.Mode G) := extend (B.Hole μ) t
abbrev Sight (t : B.Mode G) := extend (B.Eye μ) t

def total (J : ℕ) : Frame J P A E U (B.Mode G) (B.Side μ) (B.Sight μ) where
  stage
    | .inl b => (B.real μ gen J).stage b
    | .inr _ => 0
  part
    | .inl b => (B.real μ gen J).part b
    | .inr _ => fun _ => 0
  rest
    | .inl b => (B.real μ gen J).rest b
    | .inr x => fun _ => x.val.1
  oldRow
    | .inl b => (B.real μ gen J).oldRow b
    | .inr x => fun _ => x.val.1
  newHigh
    | .inl b => (B.real μ gen J).newHigh b
    | .inr x => fun _ => x.val.2
  oldHigh
    | .inl b => (B.real μ gen J).oldHigh b
    | .inr x => fun _ _ => x.val.2
  keep
    | .inl b => (B.real μ gen J).keep b
    | .inr _ => fun _ => true
  check
    | .inl b => (B.real μ gen J).check b
    | .inr _ => fun _ _ => true

abbrev Entry := PairLetter (B.Side μ) (B.Sight μ)
def normal (z : B.Record μ) : B.Entry μ := ⟨.inl z.1,z.2.1,z.2.2⟩
def extra (x : B.Exceptions) : B.Entry μ := ⟨.inr x,(),()⟩

theorem cases_entry (z : B.Entry μ) :
    (∃ a, z = B.normal μ a) ∨ (∃ x, z = B.extra μ x) := by
  rcases z with ⟨t,a,v⟩
  cases t with
  | inl b => exact .inl ⟨⟨b,a,v⟩,rfl⟩
  | inr x =>
    change Unit at a v
    cases a
    cases v
    exact .inr ⟨x,rfl⟩

variable (J : ℕ)

theorem extra_source (x : B.Exceptions) : (B.total μ gen J).src (B.extra μ x) = x.val := rfl
theorem extra_target (x : B.Exceptions) : (B.total μ gen J).dst (B.extra μ x) = x.val :=
  Prod.ext (zero_add _) rfl

theorem normal_source (z : B.Record μ) (a : (B.total μ gen J).eligible (B.normal μ z)) :
    B.covered ((B.total μ gen J).src (B.normal μ z)) := by
  change B.covered ((B.real μ gen J).src z)
  rw [B.real_source]
  exact B.covers ((B.real_admit μ gen J z).mp a).1

theorem total_exact : (B.total μ gen J).Exact (B.mark μ gen) := by
  constructor
  · intro z a
    rcases B.cases_entry μ z with ⟨z,rfl⟩ | ⟨x,rfl⟩
    · exact B.real_sound μ gen J z a
    · rw [B.extra_source,B.extra_target]
      refine ⟨⟨rfl,rfl⟩,Fin.ext ?_⟩
      change 0 = level gen J ((B.mark μ gen).label x.val - (B.mark μ gen).label x.val)
      simp
  · intro x y h
    by_cases a : B.covered x
    · obtain ⟨z,u,v,w⟩ := B.real_complete μ gen J x y h a
      exact ⟨B.normal μ z,u,v,w⟩
    · have e : x = y := ((B.same_move μ gen h).resolve_left (fun t => a t.1)).2
      let p : B.Exceptions := ⟨x,a⟩
      exact ⟨B.extra μ p,⟨rfl,rfl⟩,rfl,(B.extra_target μ gen J p).trans e⟩
  · intro z w hz hw hs ht
    rcases B.cases_entry μ z with ⟨a,rfl⟩ | ⟨x,rfl⟩ <;>
      rcases B.cases_entry μ w with ⟨b,rfl⟩ | ⟨y,rfl⟩
    · exact congrArg (B.normal μ) (B.real_injective μ gen J a b hz hw hs ht)
    · exact (y.property ((congrArg B.covered hs).mp (B.normal_source μ gen J a hz))).elim
    · exact (x.property ((congrArg B.covered hs.symm).mp (B.normal_source μ gen J b hw))).elim
    · exact congrArg (B.extra μ) (Subtype.ext hs)

end Board
end Close.Physical
