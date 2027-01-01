import Submission.Close.Physical.Real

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
variable (J : ℕ)

theorem real_sound (z : B.Record μ) (a : (B.real μ gen J).eligible z) :
    (B.mark μ gen).layout.same ((B.real μ gen J).src z) ((B.real μ gen J).dst z) ∧
      (B.real μ gen J).stage z.1 =
        Frame.grade J (B.mark μ gen) ((B.real μ gen J).src z) ((B.real μ gen J).dst z) := by
  have k := (B.real_admit μ gen J z).mp a
  rw [B.real_source,B.real_target]
  exact ⟨k.2.2.1,Fin.ext (congrArg (level gen J) k.2.2.2)⟩

theorem real_complete (x y : Atom P A E U) (h : (B.mark μ gen).layout.same x y)
    (hx : B.covered x) :
    ∃ z, (B.real μ gen J).eligible z ∧
      (B.real μ gen J).src z = x ∧ (B.real μ gen J).dst z = y := by
  rcases B.same_move μ gen h with ⟨_,hy,m⟩ | u
  · let d := (B.mark μ gen).label y - (B.mark μ gen).label x
    let z := B.record μ d (B.chosen x)
    have a : B.raw μ z = B.chosen x := B.raw_record _ _ _
    have b : B.moved μ z = B.chosen y := (B.moved_record _ _ _).trans m
    have r : B.index (B.raw μ z) = x := (congrArg B.index a).trans (B.specification hx).2
    have s : B.index (B.moved μ z) = y := (congrArg B.index b).trans (B.specification hy).2
    refine ⟨z,(B.real_admit μ gen J z).mpr ?_,
      (B.real_source μ gen J z).trans r,(B.real_target μ gen J z).trans s⟩
    unfold verified
    rw [r,s,a,b]
    exact ⟨B.chosen_spec hx,B.chosen_spec hy,h,rfl⟩
  · exact (u.1 hx).elim

theorem real_inverse (z : B.Record μ) (h : (B.real μ gen J).eligible z) :
    z = B.record μ
      ((B.mark μ gen).label ((B.real μ gen J).dst z) -
        (B.mark μ gen).label ((B.real μ gen J).src z))
      (B.chosen ((B.real μ gen J).src z)) := by
  have a := (B.real_admit μ gen J z).mp h
  rw [B.real_source,B.real_target,← a.2.2.2,a.1.2,B.record_raw]

theorem real_injective (z w : B.Record μ)
    (a : (B.real μ gen J).eligible z) (b : (B.real μ gen J).eligible w)
    (c : (B.real μ gen J).src z = (B.real μ gen J).src w)
    (d : (B.real μ gen J).dst z = (B.real μ gen J).dst w) : z = w := by
  exact (B.real_inverse μ gen J z a).trans (by
    rw [c,d]
    exact (B.real_inverse μ gen J w b).symm)

theorem exact_when_covered (h : ∀ x, B.covered x) :
    (B.real μ gen J).Exact (B.mark μ gen) :=
  ⟨B.real_sound μ gen J,fun x y e => B.real_complete μ gen J x y e (h x),
    B.real_injective μ gen J⟩

end Board
end Close.Physical
