import Submission.Close.Physical.Catalog

/-! Interpret a view, a missing string, a tag and a displacement as an
old physical word and a translation. The test for the designated lift
occurs after lookup so it can inspect the entire word. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Physical
open Close.Color Close.Join Close.Join.Sheet Face.Rows.Table Finset
namespace Board
variable {P A E U T I Q : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    [Fintype I] [Fintype Q] (B : Board P A E U T I Q)
variable {G : Type} [AddCommGroup G] [AddCommGroup T] [AddCommGroup Q]
    (μ : Motion G T I Q)
variable [Fintype G] [Fintype T] [Fintype P] [Fintype A] [Fintype E] [Fintype U]
variable (gen : ℕ → AddSubgroup G) {J : ℕ}

abbrev Record := PairLetter (B.Hole μ) (B.Eye μ)

def raw (z : B.Record μ) := B.whole μ z.1 z.2.1 z.2.2
def moved (z : B.Record μ) := μ.turn z.1.1 (B.raw μ z)

def record (g : G) (x : Word T I Q) : B.Record μ :=
  ⟨(g,x.1),Cut.hidden (B.gap μ (g,x.1)) x.2,Cut.visible (B.gap μ (g,x.1)) x.2⟩

@[simp] theorem raw_record (g : G) (x : Word T I Q) : B.raw μ (B.record μ g x) = x := by
  simp [raw,record,whole]

@[simp] theorem moved_record (g : G) (x : Word T I Q) :
    B.moved μ (B.record μ g x) = μ.turn g x := by
  simp only [moved,B.raw_record]
  rfl

@[simp] theorem record_raw (z : B.Record μ) : B.record μ z.1.1 (B.raw μ z) = z := by
  rcases z with ⟨⟨g,t⟩,a,v⟩
  simp [raw,record,whole]

def records : B.Record μ ≃ G × Word T I Q where
  toFun z := (z.1.1,B.raw μ z)
  invFun p := B.record μ p.1 p.2
  left_inv _ := B.record_raw _ _
  right_inv _ := Prod.ext rfl (B.raw_record _ _ _)

def screen (b : Batch G T) (v : B.Eye μ b) :=
  B.oldOK (B.view μ b v) = true ∧ B.newOK (μ.turn b.1 (B.view μ b v)) = true

def verified (z : B.Record μ) :=
  B.chosenWord (B.raw μ z) ∧ B.chosenWord (B.moved μ z) ∧
  (B.mark μ gen).layout.same (B.index (B.raw μ z)) (B.index (B.moved μ z)) ∧
    z.1.1 = (B.mark μ gen).label (B.index (B.moved μ z)) -
      (B.mark μ gen).label (B.index (B.raw μ z))

def real (J : ℕ) : Frame J P A E U (Batch G T) (B.Hole μ) (B.Eye μ) where
  stage b := ⟨level gen J b.1,Nat.lt_succ_of_le (level_le gen J _)⟩
  part b a := B.linear (μ.turn b.1 (B.left μ b a))
  rest b v := B.row (μ.turn b.1 (B.view μ b v))
  oldRow b v := B.row (B.view μ b v)
  newHigh b v := B.col (μ.turn b.1 (B.view μ b v))
  oldHigh b a v := B.col (B.whole μ b a v)
  keep b v := decide (B.screen μ b v)
  check b a v := decide (B.verified μ gen ⟨b,a,v⟩)

variable (J : ℕ)

theorem real_source (z : B.Record μ) :
    (B.real μ gen J).src z = B.index (B.raw μ z) :=
  Prod.ext (B.old_row μ _ _ _).symm rfl

theorem real_target (z : B.Record μ) :
    (B.real μ gen J).dst z = B.index (B.moved μ z) :=
  Prod.ext (B.affine μ _ _ _).symm (B.new_col μ _ _ _).symm

theorem screen_iff (z : B.Record μ) :
    B.screen μ z.1 z.2.2 ↔ B.oldOK (B.raw μ z) = true ∧ B.newOK (B.moved μ z) = true := by
  simp only [raw,moved,screen,B.prior,B.histogram]

theorem real_admit (z : B.Record μ) :
    (B.real μ gen J).eligible z ↔ B.verified μ gen z := by
  change (decide (B.screen μ z.1 z.2.2) = true ∧ decide (B.verified μ gen z) = true) ↔ _
  simp only [decide_eq_true_eq,B.screen_iff]
  exact ⟨And.right,fun h => ⟨⟨h.1.1.1,h.2.1.1.2⟩,h⟩⟩

end Board
end Close.Physical
