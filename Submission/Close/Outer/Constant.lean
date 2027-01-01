import Submission.Close.Outer.Stream

/-! Arithmetic on results of whole subroutines. In a finite sum
the program has a constant number of calls because the index type
is fixed before the input size. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose

open Finset
namespace Pay
variable {X : Type} {C : Context X} {D : Charge X}
    {a b : ℕ} {f g : X → ℤ}

theorem add (h : Pay C D a (M := fun _ => 1) (single f))
    (u : Live C D) (t : Pay C D b (M := fun _ => 1) (single g)) :
    Pay C D (a+(b+1)) (M := fun _ => 1) (single (fun x => f x+g x)) := by
  refine h.scalarUse (b := b+1) u ?_
  intro Y E π e x
  refine (t.pull e).scalarUse (b := 1) (u.pull e) ?_
  intro Z B ρ i y
  exact ((u.pull e).pull i).one ((i.value x).add y)

theorem multiply (h : Pay C D a (M := fun _ => 1) (single f))
    (u : Live C D) (z : ℤ) :
    Pay C D (a+1) (M := fun _ => 1) (single (fun x => z*f x)) := by
  refine h.scalarUse (b := 1) u ?_
  intro Y E π e x
  exact (u.pull e).one ((Fast.const E z).mul x)

theorem fixed {I : Type} {s : X → I → ℤ} (u : Live C D)
    (h : ∀ i, Pay C D a (M := fun _ => 1) (single (fun x => s x i))) (t : Finset I) :
    Pay C D (t.card*(a+1)+1) (M := fun _ => 1) (single (fun x => ∑ i ∈ t, s x i)) := by
  induction t using Finset.induction_on with
  | empty =>
    simpa only [card_empty,zero_mul,zero_add,sum_empty] using u.one (Fast.const C 0)
  | @insert i t hi ih =>
    rw [card_insert_of_notMem hi,show (t.card+1)*(a+1)+1 =
      a+(t.card*(a+1)+1+1) by ring]
    exact ((h i).add u ih).replace fun _ _ => (sum_insert hi).symm

end Pay
end Close.Outer
