import Submission.Close.Output.Restore

/-! Inject an orbit and an arbitrary group element into a fixed
point with its stabilizing displacement. Encoding the fixed point by
its view bounds the number of orbits without assuming a free action. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Physical
open Close.Color Close.Join Close.Join.Sheet Face.Rows.Table Finset
variable {P A E U T I Q : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    [Fintype I] [Fintype Q] (B : Board P A E U T I Q)
variable {G : Type} [AddCommGroup G] [AddCommGroup T] [AddCommGroup Q]
    (μ : Motion G T I Q)
variable [Fintype G] [Fintype T] [Fintype P] [Fintype A] [Fintype E] [Fintype U]
variable (gen : ℕ → AddSubgroup G) {J : ℕ}

namespace Motion
def classes := (univ : Finset (Word T I Q)).image μ.orbit
abbrev Class := ↥μ.classes

def classOf (x : Word T I Q) : μ.Class :=
  ⟨μ.orbit x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩

theorem represented (s : μ.Class) : ∃ x, μ.orbit x = s.val := by
  obtain ⟨x,_,e⟩ := mem_image.mp s.property
  exact ⟨x,e⟩

def rep (s : μ.Class) := (μ.represented s).choose
def point (s : μ.Class) (g : G) := μ.turn g (μ.root (μ.rep s))
def shift (s : μ.Class) (g : G) := g - μ.label (μ.point s g)

theorem orbit_root (x : Word T I Q) : μ.orbit (μ.root x) = μ.orbit x := by
  have e := μ.orbit_turn (μ.root x) (μ.label x)
  rw [μ.action] at e
  exact e.symm

theorem point_class (s : μ.Class) (g : G) : μ.classOf (μ.point s g) = s := by
  apply Subtype.ext
  change μ.orbit (μ.turn g (μ.root (μ.rep s))) = _
  rw [μ.orbit_turn,μ.orbit_root]
  exact (μ.represented s).choose_spec

theorem stabilized (s : μ.Class) (g : G) :
    μ.turn (μ.shift s g) (μ.point s g) = μ.point s g := by
  have e : μ.root (μ.point s g) = μ.root (μ.rep s) := by
    apply μ.root_eq
    rw [point,μ.orbit_turn,μ.orbit_root]
  have a := μ.action (μ.point s g)
  rw [e] at a
  calc
    _ = μ.turn (μ.shift s g) (μ.turn (μ.label (μ.point s g)) (μ.root (μ.rep s))) :=
      congrArg (μ.turn _) a.symm
    _ = _ := by rw [μ.comp,shift,sub_add_cancel]; rfl

end Motion
namespace Board

def encode (z : μ.Class × G) : Σ b, B.Eye μ b :=
  visible (B.record μ (μ.shift z.1 z.2) (μ.point z.1 z.2))

def readClass (v : Σ b, B.Eye μ b) : μ.Class × G :=
  let x := B.restoreView μ v
  (μ.classOf x,v.1.1 + μ.label x)

theorem restore : Function.LeftInverse (B.readClass μ) (B.encode μ) := by
  intro z
  have h : B.restoreView μ (B.encode μ z) = μ.point z.1 z.2 :=
    B.restore_fixed μ _ _ (μ.stabilized _ _)
  unfold readClass
  dsimp only
  rw [h,μ.point_class]
  change (z.1,μ.shift z.1 z.2 + μ.label (μ.point z.1 z.2)) = _
  rw [Motion.shift,sub_add_cancel]

theorem orbit_bound :
    μ.classes.card * Fintype.card G ≤ ∑ b, Fintype.card (B.Eye μ b) := by
  have e := Fintype.card_le_of_injective _ (B.restore μ).injective
  simpa only [Fintype.card_prod,Fintype.card_sigma,Motion.Class,Fintype.card_coe] using e

theorem names : ((univ : Finset (Atom P A E U)).image (B.name μ)).card ≤
    μ.classes.card + Fintype.card B.Exceptions := by
  let f : μ.Class ⊕ B.Exceptions → Names P A E U T I Q := Sum.elim
    (fun s => .inl s.val) (fun x => .inr x.val)
  have e : univ.image (B.name μ) ⊆ univ.image f := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    by_cases h : B.covered x
    · exact mem_image.mpr ⟨.inl (μ.classOf (B.chosen x)),mem_univ _,by simp [name,h,f,Motion.classOf]⟩
    · exact mem_image.mpr ⟨.inr ⟨x,h⟩,mem_univ _,by simp [name,h,f]⟩
  exact (card_le_card e).trans (card_image_le.trans (by
    simp only [card_univ,Fintype.card_sum,Motion.Class,Fintype.card_coe] <;> exact le_rfl))

end Board
end Close.Physical
