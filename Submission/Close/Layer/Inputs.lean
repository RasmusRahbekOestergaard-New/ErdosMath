import Submission.Close.Layer.Palette

/-! Replace padding by a position projection, a color test and a single
weight. This does not enumerate possible preimages of the index. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Color
open Word3 Word3.Ram Word3.Denom BOne.Arrays

theorem same_series {X A : Type} [Fintype A] [Nonempty A] {C : Context X} {n : X → ℕ}
    {u v : (x : X) → Fin (n x) → A} [DecidableEq A]
    (w : Width C n) (hu : Series C u) (hv : Series C v) :
    Tests C (fun x => u x = v x) := by
  let e := Fintype.equivFin A
  have a := hu.pack w Fintype.card_pos e
  have b := hv.pack w Fintype.card_pos e
  refine Tests.change (P := fun x => (Numbering.vectors e _ (u x)).val =
    (Numbering.vectors e _ (v x)).val) (a.eq b) ?_
  intro x
  exact Fin.ext_iff.symm.trans (Numbering.vectors e _).injective.eq_iff

theorem inverse_pad {I K : Type} [Fintype I] [DecidableEq K] (e : I ↪ K)
    (π : K → I) (inv : ∀ i, π (e i) = i) (w : I → ℤ) (u : K) :
    (if e (π u) = u then w (π u) else 0) = pad e w u := by
  by_cases h : ∃ i, e i = u
  · obtain ⟨i,rfl⟩ := h
    rw [inv,if_pos rfl,pad_at]
  · rw [if_neg (fun eq => h ⟨_,eq⟩),pad_zero e w (fun i eq => h ⟨i,eq⟩)]

def origin {d : ℕ} {H E U W : Type} (i : Ax d (Letter H E U W)) : Position d H E :=
  (fun j => (i j).1.1, fun j => (i j).1.2.1)

variable {X P A E U W : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype P] [Fintype A] [Fintype E] [Fintype U] [Fintype W]
    {C : Context X} {n : X → ℕ} {l : ℕ}
    {L : (x : X) → PackedGrid (n x) l P A E U W}

theorem Ready.inputA (r : Ready C n L) (w : Width C n) :
    Access C n (fun x => leftData (L x)) := by
  intro Y D π e i hi
  have p : Coordinate D (n := n ∘ π) (fun y => origin (i y)) :=
    ⟨hi.map (fun u => u.1.1),hi.map (fun u => u.1.2.1)⟩
  have a := r e _ p
  have v : Series D (N := n ∘ π) (fun y => emitA (L (π y)) (origin (i y))) :=
    (p.high.pair (p.low.pair a.frontA)).pair a.tailA
  have t := same_series (w.pull e) v hi
  apply (Fast.ite t a.left (Fast.const D 0)).change
  intro y
  let u := emitA (L (π y))
  have inv (j) : origin (u j) = j := rfl
  unfold leftData pad
  split
  · rename_i h
    dsimp only
    rw [Finset.sum_eq_single (origin (i y))]
    · exact (if_pos h).symm
    · intro j _ hj
      exact if_neg (fun eq => hj (u.injective (eq.trans h.symm)))
    · simp
  · rename_i h
    symm
    apply Finset.sum_eq_zero
    intro j _
    apply if_neg
    intro eq
    apply h
    have hj : origin (i y) = j := (congrArg origin eq.symm).trans (inv j)
    exact (congrArg u hj).trans eq

theorem Ready.inputB (r : Ready C n L) (w : Width C n) :
    Access C n (fun x => rightData (L x)) := by
  intro Y D π e i hi
  have p : Coordinate D (n := n ∘ π) (fun y => origin (i y)) :=
    ⟨hi.map (fun u => u.1.1),hi.map (fun u => u.1.2.1)⟩
  have a := r e _ p
  have v : Series D (N := n ∘ π) (fun y => emitB (L (π y)) (origin (i y))) :=
    (p.high.pair (p.low.pair a.frontB)).pair a.tailB
  have t := same_series (w.pull e) v hi
  apply (Fast.ite t a.right (Fast.const D 0)).change
  intro y
  let u := emitB (L (π y))
  have inv (j) : origin (u j) = j := rfl
  unfold rightData pad
  split
  · rename_i h
    dsimp only
    rw [Finset.sum_eq_single (origin (i y))]
    · exact (if_pos h).symm
    · intro j _ hj
      exact if_neg (fun eq => hj (u.injective (eq.trans h.symm)))
    · simp
  · rename_i h
    symm
    apply Finset.sum_eq_zero
    intro j _
    apply if_neg
    intro eq
    apply h
    have hj : origin (i y) = j := (congrArg origin eq.symm).trans (inv j)
    exact (congrArg u hj).trans eq

end Close.Color
