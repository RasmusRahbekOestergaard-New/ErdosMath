import Submission.Close.Physical.Bundle

/-! Fixed coordinate translations. The same construction covers the
nine-point plane and actions with nontrivial stabilizers. A fixed
numbering breaks both ties, once per orbit and once per element. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Physical
open Close.Color Close.Join Close.Join.Sheet Face.Rows.Table Finset

abbrev Bits (I Q : Type) := I × Q → Bool
abbrev Word (T I Q : Type) := T × Bits I Q
abbrev Plane := ZMod 3 × ZMod 3

structure Motion (G T I Q : Type) [AddCommGroup G] [AddCommGroup T] [AddCommGroup Q] where
  tag : G →+ T
  move : G →+ (I → Q)

def pick {A : Type} [Fintype A] (s : Finset A) (h : s.Nonempty) : A :=
  (Fintype.equivFin A).symm ((s.image (Fintype.equivFin A)).min'
    (h.image (Fintype.equivFin A)))

theorem pick_mem {A : Type} [Fintype A] (s : Finset A) (h : s.Nonempty) : pick s h ∈ s := by
  obtain ⟨x,hx,e⟩ := mem_image.mp (min'_mem (s.image (Fintype.equivFin A))
    (h.image (Fintype.equivFin A)))
  rwa [pick,← e,Equiv.symm_apply_apply]

namespace Motion
variable {G T I Q : Type} [AddCommGroup G] [AddCommGroup T] [AddCommGroup Q]
    (μ : Motion G T I Q)

def forward (g : G) : Equiv.Perm (I × Q) where
  toFun j := (j.1,j.2 + μ.move g j.1)
  invFun j := (j.1,j.2 - μ.move g j.1)
  left_inv j := by simp
  right_inv j := by simp

def turn (g : G) (x : Word T I Q) : Word T I Q :=
  (x.1 + μ.tag g,x.2 ∘ (μ.forward g).symm)

@[simp] theorem fixed (x : Word T I Q) : μ.turn 0 x = x := by
  apply Prod.ext
  · simp [turn]
  · funext j
    simp [turn,forward]

theorem comp (g h : G) (x : Word T I Q) : μ.turn g (μ.turn h x) = μ.turn (g+h) x := by
  apply Prod.ext
  · simp only [turn,map_add]
    abel
  · funext j
    change x.2 (j.1,j.2 - μ.move g j.1 - μ.move h j.1) =
      x.2 (j.1,j.2 - μ.move (g+h) j.1)
    simp [sub_sub]

theorem invert (g : G) (x : Word T I Q) : μ.turn (-g) (μ.turn g x) = x := by
  rw [μ.comp,neg_add_cancel,μ.fixed]

variable [Fintype G] [Fintype T] [Fintype I] [Fintype Q]

def orbit (x : Word T I Q) := univ.image (fun g => μ.turn g x)

theorem member (x : Word T I Q) : x ∈ μ.orbit x :=
  mem_image.mpr ⟨0,mem_univ _,μ.fixed _⟩

theorem orbit_turn (x : Word T I Q) (g : G) : μ.orbit (μ.turn g x) = μ.orbit x := by
  ext y
  constructor
  · intro h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨k+g,mem_univ _,(μ.comp _ _ _).symm⟩
  · intro h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨k-g,mem_univ _,by rw [μ.comp,sub_add_cancel]⟩

def root (x : Word T I Q) := pick (μ.orbit x) ⟨x,μ.member x⟩

theorem root_eq {x y : Word T I Q} (e : μ.orbit x = μ.orbit y) :
    μ.root x = μ.root y := by
  exact congrArg (fun s : {s : Finset (Word T I Q) // s.Nonempty} => pick s.val s.property)
    (show (⟨μ.orbit x,⟨x,μ.member x⟩⟩ : {s : Finset (Word T I Q) // s.Nonempty}) =
      ⟨μ.orbit y,⟨y,μ.member y⟩⟩ from Subtype.ext e)

def choices (x : Word T I Q) := univ.filter (fun g => μ.turn g (μ.root x) = x)

theorem has_choice (x : Word T I Q) : (μ.choices x).Nonempty := by
  have h : μ.root x ∈ μ.orbit x := pick_mem _ _
  obtain ⟨g,_,hg⟩ := mem_image.mp h
  exact ⟨-g,mem_filter.mpr ⟨mem_univ _,by rw [← hg,μ.invert]⟩⟩

def label (x : Word T I Q) := pick (μ.choices x) (μ.has_choice x)

theorem action (x : Word T I Q) : μ.turn (μ.label x) (μ.root x) = x :=
  (mem_filter.mp (pick_mem (μ.choices x) (μ.has_choice x))).2

theorem difference {x y : Word T I Q} (e : μ.orbit x = μ.orbit y) :
    μ.turn (μ.label y - μ.label x) x = y := by
  calc
    _ = μ.turn (μ.label y - μ.label x) (μ.turn (μ.label x) (μ.root x)) :=
      congrArg (μ.turn _) (μ.action x).symm
    _ = _ := by rw [μ.comp,sub_add_cancel,μ.root_eq e,μ.action]

theorem label_inj {x y : Word T I Q} (e : μ.orbit x = μ.orbit y) (h : μ.label x = μ.label y) :
    x = y := by simpa [h] using μ.difference e

end Motion
end Close.Physical
