import Submission.Close.Physical.Board

/-! The fixed finite catalogue is total even before a covering estimate
is supplied. Every uncovered logical point has a singleton orbit.
A complete board has no such point and no extra physical view. -/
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

def fibre (x : Atom P A E U) : Finset (Word T I Q) :=
  univ.filter (fun p => B.valid p ∧ B.index p = x)

def covered (x : Atom P A E U) := (B.fibre x).Nonempty

def chosen (x : Atom P A E U) : Word T I Q :=
  if h : B.covered x then pick (B.fibre x) h else (0,fun _ => false)

theorem specification {x : Atom P A E U} (h : B.covered x) :
    B.valid (B.chosen x) ∧ B.index (B.chosen x) = x := by
  have k : B.chosen x ∈ B.fibre x := by
    rw [chosen,dif_pos h]
    exact pick_mem _ _
  exact (mem_filter.mp k).2

def chosenWord (x : Word T I Q) := B.valid x ∧ B.chosen (B.index x) = x

theorem chosen_spec {x : Atom P A E U} (h : B.covered x) : B.chosenWord (B.chosen x) :=
  ⟨(B.specification h).1,congrArg B.chosen (B.specification h).2⟩

theorem covers {x : Word T I Q} (h : B.chosenWord x) : B.covered (B.index x) :=
  ⟨x,mem_filter.mpr ⟨mem_univ _,h.1,rfl⟩⟩

abbrev Exceptions := {x : Atom P A E U // ¬ B.covered x}

abbrev Names (P A E U T I Q : Type) := Finset (Word T I Q) ⊕ Atom P A E U

def name (x : Atom P A E U) : Names P A E U T I Q :=
  if B.covered x then .inl (μ.orbit (B.chosen x)) else .inr x

def mark : Marking P A E U G (Names P A E U T I Q) where
  orbit := B.name μ
  label x := μ.label (B.chosen x)
  gen := gen

omit [Fintype P] [Fintype A] [Fintype E] [Fintype U] in
theorem name_cases {x y : Atom P A E U} (h : B.name μ x = B.name μ y) :
    (B.covered x ∧ B.covered y ∧ μ.orbit (B.chosen x) = μ.orbit (B.chosen y)) ∨
      (¬B.covered x ∧ x = y) := by
  by_cases hx : B.covered x
  · by_cases hy : B.covered y
    · exact .inl ⟨hx,hy,by simpa [name,hx,hy] using h⟩
    · simp [name,hx,hy] at h
  · by_cases hy : B.covered y
    · simp [name,hx,hy] at h
    · exact .inr ⟨hx,by simpa [name,hx,hy] using h⟩

theorem same_move {x y : Atom P A E U}
    (h : (B.mark μ gen).layout.same x y) :
    (B.covered x ∧ B.covered y ∧
      μ.turn ((B.mark μ gen).label y - (B.mark μ gen).label x) (B.chosen x) = B.chosen y) ∨
        (¬ B.covered x ∧ x = y) := by
  rcases B.name_cases μ h.2 with ⟨a,b,c⟩ | u
  · exact .inl ⟨a,b,μ.difference c⟩
  · exact .inr u

theorem injective_in_orbit {x y : Atom P A E U}
    (h : (B.mark μ gen).layout.same x y)
    (e : (B.mark μ gen).label x = (B.mark μ gen).label y) : x = y := by
  rcases B.same_move μ gen h with ⟨a,b,c⟩ | u
  · rw [e,sub_self,μ.fixed] at c
    exact (B.specification a).2.symm.trans
      ((congrArg B.index c).trans (B.specification b).2)
  · exact u.2

theorem empty_exceptions (h : ∀ x, B.covered x) : Fintype.card B.Exceptions = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun x => x.property (h x.val)⟩

end Board
end Close.Physical
