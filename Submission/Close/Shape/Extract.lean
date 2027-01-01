/- Uses the positive-power argument of BOne.RankExtract (Chang Xu,
   Apache-2.0). Here the exact rank is identified with the input
   of the offline search, without choosing a common power in advance. -/
import Submission.Close.Shape.Trials
import Submission.OAI.LinearAlgebra.SpectralBooks.Tensor

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Shape
open Close.Color Close.Space Close.Construction Fintype
open Close.Tensor.Transform

variable {p a l : ℕ} [Fact p.Prime]
open OAI.LinearAlgebra.SpectralBooks
open OAI.MatrixMultiplication.Foundation

variable {A O B : Type} {T : A → O → B → ℚ} {k r : ℕ}

theorem exact_iff : Search.Exact T k r ↔
    OAI.MatrixMultiplication.Foundation.Tensor.RankAtMost (OAI.MatrixMultiplication.Foundation.Tensor.power T k) r := by
  constructor
  · rintro ⟨D,h⟩
    exact ⟨D.left,D.out,D.right,funext fun x => funext fun y => funext fun z => h x y z⟩
  · rintro ⟨u,v,w,h⟩
    exact ⟨⟨u,v,w⟩,fun x y z => congrFun (congrFun (congrFun h x) y) z⟩

variable [Fintype A] [Fintype O] [Fintype B]

theorem short (h : asymptoticRank T < (r:ℝ)) : Search.Short T r := by
  unfold asymptoticRank at h
  obtain ⟨j,hj⟩ := exists_lt_of_ciInf_lt h
  have e := pow_le_pow_left₀ (by positivity) hj.le (j+1)
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _),Nat.cast_succ,
    inv_mul_cancel₀ (by positivity : (j+1:ℝ) ≠ 0),Real.rpow_one] at e
  have fit : tensorRank (OAI.MatrixMultiplication.Foundation.Tensor.power T (j+1)) ≤ r^(j+1) := by exact_mod_cast e
  obtain ⟨D,hD⟩ := exact_iff.mpr (rankAtMost_tensorRank (OAI.MatrixMultiplication.Foundation.Tensor.power T (j+1)))
  exact Search.from_formula (Nat.succ_pos j) D hD fit

end Close.Shape
