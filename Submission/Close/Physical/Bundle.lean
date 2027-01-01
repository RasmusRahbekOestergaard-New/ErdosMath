import Submission.Close.Physical.Frame

/-! Lift the local code to an arbitrary packing length, including
the empty pack. A diagonal component can accompany moving components. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Physical
open Close.Color Close.Join Close.Join.Sheet Face.Rows.Table Finset
namespace Frame
variable {P A E U D G O : Type} {F V : D → Type} {J l : ℕ}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup G]
    (B : Frame J P A E U D F V) (M : Marking P A E U G O)

theorem unsplit {x y : Bundle l P A E U} (h : Marking.split x = Marking.split y) : x = y :=
  (Marking.bundle l P A E U).symm.injective h

theorem sheet_exact (h : B.Exact M) (l : ℕ) : M.Complete (B.sheet l) := by
  constructor
  · intro z hz
    have a (i) := h.sound _ ((B.accepted z).mp hz i)
    constructor
    · unfold Marking.relation
      rw [B.src_eq,B.dst_eq]
      exact fun i => (a i).1
    · funext i
      unfold Marking.profile
      simp only [B.src_eq,B.dst_eq]
      exact (a i).2
  · intro x y eq
    choose z hz using fun i => h.complete _ _ (eq i)
    refine ⟨pack z,(B.accepted _).mpr (fun i => (hz i).1),unsplit ?_,unsplit ?_⟩
    · rw [B.src_eq]
      exact funext fun i => (hz i).2.1
    · rw [B.dst_eq]
      exact funext fun i => (hz i).2.2
  · intro z w a b x y
    have e := congrArg Marking.split x
    have f := congrArg Marking.split y
    rw [B.src_eq,B.src_eq] at e
    rw [B.dst_eq,B.dst_eq] at f
    have eq : unpack z = unpack w := funext fun i =>
      h.unique _ _ ((B.accepted _).mp a i) ((B.accepted _).mp b i)
        (congrFun e i) (congrFun f i)
    exact congrArg pack eq

end Frame
end Close.Physical
