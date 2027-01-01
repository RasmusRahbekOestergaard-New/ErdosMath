import Submission.Close.Physical.Header

/-! A view determines the entire word whenever the old and new
physical row bits agree. This includes fixed points. No property of
the row decoder or of its distribution is required. -/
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

def restoreView (z : Σ b, B.Eye μ b) : Word T I Q :=
  let x := B.view μ z.1 z.2
  let q := μ.turn z.1.1 x
  μ.turn (-z.1.1) (q.1,fun i => B.rowBits x i || B.colBits q i)

theorem fuse (x : Word T I Q) :
    (fun i => B.rowBits x i || B.colBits x i) = x.2 := by
  funext i
  cases h : B.mask x.1 i <;> simp [rowBits,colBits,h]

theorem restore_record (z : B.Record μ)
    (h : B.rowBits (B.raw μ z) = B.rowBits (B.moved μ z)) :
    B.restoreView μ (visible z) = B.raw μ z := by
  have e : B.rowBits (B.view μ z.1 z.2.2) = B.rowBits (B.moved μ z) :=
    (B.old_seen μ z.1 z.2.1 z.2.2).symm.trans h
  have v : B.colBits (μ.turn z.1.1 (B.view μ z.1 z.2.2)) = B.colBits (B.moved μ z) :=
    (B.new_seen μ z.1 z.2.1 z.2.2).symm
  change μ.turn (-z.1.1) ((B.moved μ z).1,fun i => B.rowBits (B.view μ z.1 z.2.2) i ||
    B.colBits (μ.turn z.1.1 (B.view μ z.1 z.2.2)) i) = _
  rw [e,v,B.fuse]
  exact μ.invert z.1.1 (B.raw μ z)

theorem restore_fixed (x : Word T I Q) (g : G) (h : μ.turn g x = x) :
    B.restoreView μ (visible (B.record μ g x)) = x := by
  have e : B.rowBits (B.raw μ (B.record μ g x)) = B.rowBits (B.moved μ (B.record μ g x)) := by
    rw [B.raw_record,B.moved_record,h]
  exact (B.restore_record μ _ e).trans (B.raw_record μ g x)

end Board
end Close.Physical
