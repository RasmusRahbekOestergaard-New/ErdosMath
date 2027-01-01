import Submission.Close.Score.Counts

/-! A trie hit has exactly one left position for a fixed missing
word, visible word and right low index. Every hit is charged, including
an invalid physical representation or a rejected diagonal. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Score
open Close.Color Close.Join Close.Join.Sheet Face.Rows Face.Rows.Table BOne.Mixed Finset

variable {H E U W D : Type} {F V : D → Type} {l J d : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W]
    (S : Sheet l J H E U D F V) (L : Grid d H E U W)
variable {Z : Type} (P : Rule Z U W) (m : Ax d Z)
variable [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]
    [∀ t, Nonempty (F t)] [∀ t, Nonempty (V t)]
variable [Fintype D]

theorem hits (t : Ax d D) (v : Fin (width V t)) (j : Low d E) :
    (Join.hits (S.leftCode L t) (S.rightCode L t v j)).card =
      ∑ a : Family F t, flag (compatible S L (exactRule U W) (endMode d) false
        (word t a (vectors V t v)) ((numbering E d).symm j)) := by
  rw [Join.hits,BOne.Interval.population,Finset.card_filter]
  let view := vectors V t v
  let low := (numbering E d).symm j
  let test := fun z : Family F t × Position d H E =>
    if S.lhsKey L t z.1 z.2 = S.rhsKey L t view low then 1 else (0 : ℕ)
  calc
    _ = ∑ z, test z := by
      refine Fintype.sum_equiv (leftIndex H E F t) _ _ fun i => ?_
      simp only [leftCode,rightCode,test,view,low,serial_inj]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      let z := word t a view
      simp only [test,S.match_iff]
      rw [sum_eq_single (lhs S z low)]
      · change (if lhs S z low = lhs S z low ∧
          L.pass (old S z) (lhs S z low) (rhs S z low) (dest S z).2 then 1 else (0 : ℕ)) =
          flag (compatible S L (exactRule U W) (endMode d) false z low)
        simp only [eq_self_iff_true,true_and,compatible_final,flag]
      · intro x _ h
        exact if_neg (fun m => h m.1)
      · simp

theorem per_view (t : Ax d D) (v : Fin (width V t)) :
    (if S.filterView L t v then
        ∑ j, ((Join.hits (S.leftCode L t) (S.rightCode L t v j)).card+1) else 0) =
    (Fintype.card E ^ d)*flag (observed S L (exactRule U W) (endMode d) (pair V t (vectors V t v))) +
      ∑ a : Family F t, ∑ j : Ax d E, flag (accepted S L (exactRule U W) (endMode d) false
        (word t a (vectors V t v)) j) := by
  let w := vectors V t v
  have r (a : Family F t) : visible ∘ word t a (vectors V t v) = pair V t (vectors V t v) := rfl
  simp only [filterView,decide_eq_true_eq,hits,accepted,r,observed_final]
  by_cases h : S.eligible L t (vectors V t v)
  · simp only [if_pos h,h,true_and,if_true,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul]
    rw [add_comm,sum_comm]
    simp only [flag,if_true,mul_one]
    apply congrArg (Fintype.card E ^ d + ·)
    apply sum_congr rfl
    intro a _
    exact (numbering E d).symm.sum_comp (fun j => if compatible S L (exactRule U W) (endMode d)
      false (word t a w) j then 1 else (0 : ℕ))
  · simp [h,flag]

theorem scan (t : Ax d D) :
    Join.scan (S.leftCode L t) (S.filterView L t) (S.rightCode L t) =
      width V t + (Fintype.card E)^d * views S L (exactRule U W) (endMode d) t +
        hitCount S L (exactRule U W) (endMode d) false t := by
  unfold Join.scan views hitCount
  simp_rw [per_view]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  rw [add_comm,← add_assoc,← mul_sum]
  apply congrArg₂ (· + ·)
  · exact congrArg (fun a => width V t + Fintype.card E ^ d * a)
      ((vectors V t).sum_comp (fun v => flag (observed S L (exactRule U W) (endMode d) (pair V t v))))
  · rw [sum_comm]
    apply sum_congr rfl
    intro a _
    exact (vectors V t).sum_comp (fun v => ∑ j : Ax d E, flag
      (accepted S L (exactRule U W) (endMode d) false (word t a v) j))

theorem fee (t : Ax d D) :
    S.price L t = leftCount H E F t * (depth H E U W F d + 1) + width V t +
      (Fintype.card E)^d * views S L (exactRule U W) (endMode d) t +
        hitCount S L (exactRule U W) (endMode d) false t := by
  rw [price,scan]
  omega

end Close.Score
