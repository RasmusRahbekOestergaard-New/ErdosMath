import Submission.Close.Cover.Trilinear

/-! Put the first and second moments on the input banks. The third
moment is multiplied into the decoded group sum. The third address
is a difference, so no table of pairs is created. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Outer.Tables Word3.Rank Finset
namespace Cover
open FilterRows

variable {p n s b : ℕ} [Fact p.Prime]
    (x : Fin n → Dig p s) (r : Plan p s b) (j : ℕ)

namespace Bin
variable (target : Dig p s)

variable {H E : Type} [AddCommGroup H] [AddCommGroup E] [Fintype H] [Fintype E]
    {d : ℕ} (L : Loc d H E ≃+ Dig p b)

def input (e f : ℕ) : Ink p d s H E where
  left z := name x r (L z)
  right z := name x r (L z)
  target z := target - name x r (third r target (L z))
  f z := moment x r e (L z)
  g z := moment x r f (L z)

def weigh (g : ℕ) (z : Loc d H E) := moment x r g (third r target (L z))

theorem render (e f g : ℕ) :
    ∑ i, weigh x r target L g (dest (key i)) * (input x r target L e f).output i =
      value x r target e f g := by
  rw [Ink.restore,← exact_tensor]
  let h := fun a v => moment x r e a * (moment x r f v *
    ∑ c, moment x r g c * test x r target a v c)
  have t : tensor x r target e f g = ∑ a, ∑ v, h (L a) (L v) := by
    calc
      _ = ∑ a, ∑ v, h a v := by
        unfold tensor h
        simp only [mul_sum]
      _ = ∑ a, ∑ v, h (L a) (L v) := by
        have inner (a) : (∑ v, h (L a) (L v)) = ∑ v, h (L a) v :=
          Equiv.sum_comp L.toEquiv (h (L a))
        simp_rw [inner]
        exact (Equiv.sum_comp L.toEquiv (fun a => ∑ v, h a v)).symm
  rw [t]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro v _
  simp only [h,last,weigh,input,map_add]
  split_ifs <;> ring

end Bin
end Cover
end Close.Outer
