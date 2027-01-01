import Submission.Close.Physical.Cut

/-! A row consists of a bias and contributions from the non-source
sites. The source decoder can be arbitrary. The two preliminary
filters see only the coordinates on their own side. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Physical
open Close.Color Close.Join Close.Join.Sheet Face.Rows.Table Finset

structure Board (P A E U T I Q : Type) where
  mask : T → I × Q → Bool
  bias : T → R P A E U
  coeff : T → I × Q → R P A E U
  decode : T → Bits I Q → P × A
  rowOK : T → Bits I Q → Bool
  supply : T → Bits I Q → Bool

namespace Board

variable {P A E U T I Q : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    [Fintype I] [Fintype Q] (B : Board P A E U T I Q)

def rowBits (x : Word T I Q) : Bits I Q :=
  fun i => if B.mask x.1 i then false else x.2 i

def colBits (x : Word T I Q) : Bits I Q :=
  fun i => if B.mask x.1 i then x.2 i else false

def linear (x : Word T I Q) : R P A E U :=
  ∑ i, if B.rowBits x i then B.coeff x.1 i else 0

def row (x : Word T I Q) := B.linear x + B.bias x.1
def col (x : Word T I Q) := B.decode x.1 (B.colBits x)
def index (x : Word T I Q) : Atom P A E U := (B.row x,B.col x)

def oldOK (x : Word T I Q) := B.rowOK x.1 (B.rowBits x)
def newOK (x : Word T I Q) := B.supply x.1 (B.colBits x)
def valid (x : Word T I Q) := B.oldOK x = true ∧ B.newOK x = true

variable {G : Type} [AddCommGroup G] [AddCommGroup T] [AddCommGroup Q]
    (μ : Motion G T I Q)

abbrev Batch (G T : Type) := G × T

def gap (b : Batch G T) (i : I × Q) :=
  B.mask b.2 i = true ∧ B.mask (b.2 + μ.tag b.1) (μ.forward b.1 i) = false

abbrev Hole (b : Batch G T) := Cut.Missing (B.gap μ b)
abbrev Eye (b : Batch G T) := Cut.View (B.gap μ b)

def whole (b : Batch G T) (a : B.Hole μ b) (v : B.Eye μ b) : Word T I Q :=
  (b.2,Cut.full (B.gap μ b) a v)

def left (b : Batch G T) (a : B.Hole μ b) : Word T I Q :=
  (b.2,Cut.left (B.gap μ b) a)

def view (b : Batch G T) (v : B.Eye μ b) : Word T I Q :=
  (b.2,Cut.right (B.gap μ b) v)

variable (b : Batch G T) (a : B.Hole μ b) (v : B.Eye μ b)

theorem old_seen : B.rowBits (B.whole μ b a v) = B.rowBits (B.view μ b v) := by
  funext i
  by_cases h : B.mask b.2 i = true
  · simp [rowBits,whole,view,h]
  · have e := Cut.on_view (B.gap μ b) a v i (fun t => h t.1)
    simp only [rowBits,whole,view,e]; congr 1 <;> exact Subsingleton.elim _ _

theorem new_seen :
    B.colBits (μ.turn b.1 (B.whole μ b a v)) = B.colBits (μ.turn b.1 (B.view μ b v)) := by
  funext i
  let j := (μ.forward b.1).symm i
  change (if B.mask (b.2+μ.tag b.1) i then Cut.full (B.gap μ b) a v j else false) =
    (if B.mask (b.2+μ.tag b.1) i then Cut.right (B.gap μ b) v j else false)
  split
  · rename_i yes
    apply Cut.on_view
    intro t
    have no := t.2
    rw [show μ.forward b.1 j = i from Equiv.apply_symm_apply _ _,yes] at no
    contradiction
  · rfl

theorem old_row : B.row (B.whole μ b a v) = B.row (B.view μ b v) := by
  simp only [row,linear,B.old_seen] <;> rfl

theorem new_col : B.col (μ.turn b.1 (B.whole μ b a v)) = B.col (μ.turn b.1 (B.view μ b v)) := by
  simp only [col,B.new_seen] <;> rfl

theorem prior : B.oldOK (B.whole μ b a v) = B.oldOK (B.view μ b v) := by
  simp only [oldOK,B.old_seen] <;> rfl

theorem histogram :
    B.newOK (μ.turn b.1 (B.whole μ b a v)) = B.newOK (μ.turn b.1 (B.view μ b v)) := by
  simp only [newOK,B.new_seen] <;> rfl

theorem affine :
    B.row (μ.turn b.1 (B.whole μ b a v)) =
    B.linear (μ.turn b.1 (B.left μ b a)) + B.row (μ.turn b.1 (B.view μ b v)) := by
  rw [row,row,← add_assoc]
  apply congrArg (· + B.bias (b.2 + μ.tag b.1))
  unfold linear
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : B.mask (b.2 + μ.tag b.1) i = true
  · simp [rowBits,Motion.turn,whole,left,view,h]
  · simpa [rowBits,Motion.turn,whole,left,view,h,Function.comp_apply] using Cut.split (B.gap μ b) a v ((μ.forward b.1).symm i) (B.coeff (b.2 + μ.tag b.1) i)

end Board
end Close.Physical
