import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

noncomputable section
namespace BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]

def adj (x : SkewMonoidAlgebra A G) : SkewMonoidAlgebra A G :=
  x.sum fun g a => single g⁻¹ (g⁻¹ • star a)

def expect (x : SkewMonoidAlgebra A G) : A := x.coeff 1

@[simp] theorem adj_coeff (x : SkewMonoidAlgebra A G) (g : G) :
    (adj x).coeff g = g • star (x.coeff g⁻¹) := by
  classical
  rw [adj, coeff_sum, sum_def', Finset.sum_eq_single g⁻¹]
  · simp
  · intro b _ hb
    have ne : b⁻¹ ≠ g := fun he => hb (by rw [← he, inv_inv])
    simp [ne]
  · intro h
    simp [show x.coeff g⁻¹ = 0 by simpa [mem_support_iff] using h]

@[simp] theorem adj_add (x y : SkewMonoidAlgebra A G) : adj (x+y) = adj x + adj y := by
  ext g
  simp [adj_coeff]

@[simp] theorem adj_single (g : G) (a : A) :
    adj (single g a) = single g⁻¹ (g⁻¹ • star a) := by
  rw [adj, sum_single_index (by simp)]

section Order
variable [PartialOrder A] [StarOrderedRing A]

end Order
section Completion
variable {B : Type*} [CStarAlgebra B]

/-- Fourier data for a completion. No positivity or faithfulness of the
identity coefficient is assumed. -/
structure FourierModel (G A B : Type*) [Group G] [CStarAlgebra A] [MulSemiringAction G A]
    [CStarAlgebra B] where
  j : SkewMonoidAlgebra A G →+* B
  dense : DenseRange j
  adjoint : ∀ x, j (adj x) = star (j x)
  c : G → B →L[ℂ] A
  coeff : ∀ g x, c g (j x) = x.coeff g

namespace FourierModel
variable (M : FourierModel G A B)

def E := M.c 1

@[simp] theorem eval (x : SkewMonoidAlgebra A G) : M.E (M.j x) = expect x := M.coeff 1 x

@[simp] theorem retract (a : A) : M.E (M.j (single 1 a)) = a := by
  simp [expect]

variable [PartialOrder A] [StarOrderedRing A]

variable [PartialOrder B] [StarOrderedRing B]

end FourierModel
end Completion
end BrownOzawa41
