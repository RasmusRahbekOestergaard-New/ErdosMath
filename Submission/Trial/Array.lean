import Submission.Trial.Bill
import Submission.Word3.Six

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000
namespace Face.Padded
open Word3.Format OAI.LinearAlgebra.MatrixExponent.Spectral
open scoped Classical
structure FitsBlock (w : Size) (i j k a c b : ℕ) : Prop where
  ac : w.ac ≤ 2^i
  ab : w.ab ≤ 2^j
  cb : w.cb ≤ 2^k
  a_le : w.a ≤ 2^a
  c_le : w.c ≤ 2^c
  b_le : w.b ≤ 2^b

def factors (F : Type) [Field F] (i j k a c b : ℕ) : Tensor F Word3.Format.Sites :=
  factor F (three 0 1) i * factor F (three 0 2) j * factor F (three 1 2) k *
  factor F (two 0) a * factor F (two 1) c * factor F (two 2) b

theorem block_view {F : Type} [Field F] {w : Size} {i j k a c b : ℕ}
    (h : FitsBlock w i j k a c b) : Tensor.signals F (view w) ≤ factors F i j k a c b := by
  simp only [view, combine_mul, factors]
  exact both (both (both (both (both
    (shared_le F _ (Finset.insert_nonempty _ _) h.ac)
    (shared_le F _ (Finset.insert_nonempty _ _) h.ab))
    (shared_le F _ (Finset.insert_nonempty _ _) h.cb))
    (shared_le F _ (Finset.insert_nonempty _ _) h.a_le))
    (shared_le F _ (Finset.insert_nonempty _ _) h.c_le))
    (shared_le F _ (Finset.insert_nonempty _ _) h.b_le)

theorem restrict_general {F : Type} [Field F] {w : Size} {Y : Type} [Fintype Y]
    (T : Four F Y w) {i j k a c b : ℕ} (h : FitsBlock w i j k a c b) :
    Tensor.pad Unit (Tensor.array T.value) ≤ factors F i j k a c b := by
  refine (recognize T.value (view w) T.localMap T.coeff ?_).trans (block_view h)
  intro x
  unfold Four.value
  apply Finset.sum_congr rfl
  intro l _
  rw [view_aux, Four.leg]

end Face.Padded
