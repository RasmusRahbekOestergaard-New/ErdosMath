import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Brown–Ozawa §4.1 — the canonical expectation on a discrete crossed product
Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

Finite Fourier sums use Mathlib's skew monoid algebra. The last section
works with a completion equipped with continuous Fourier coefficients.
-/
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

theorem involution (hs : ∀ (g : G) (a : A), star (g • a) = g • star a)
    (x : SkewMonoidAlgebra A G) : adj (adj x) = x := by
  ext g
  simp [hs]

theorem reverse_mul (hs : ∀ (g : G) (a : A), star (g • a) = g • star a)
    (x y : SkewMonoidAlgebra A G) : adj (x * y) = adj y * adj x := by
  induction x using SkewMonoidAlgebra.induction_on' with
  | add x z hx hz => rw [add_mul, adj_add, hx, hz, adj_add, mul_add]
  | single g a =>
    induction y using SkewMonoidAlgebra.induction_on' with
    | add y z hy hz => rw [mul_add, adj_add, hy, hz, adj_add, add_mul]
    | single k b => simp [star_mul, hs, mul_smul, smul_mul']

theorem bimodule (x : SkewMonoidAlgebra A G) (a b : A) :
    expect (single 1 a * x * single 1 b) = a * expect x * b := by
  simp [expect]

theorem recover (x : SkewMonoidAlgebra A G) (g : G) :
    expect (x * single g⁻¹ 1) = x.coeff g := by simp [expect]

/-- The diagonal Fourier coefficient of x y* is the sum of coefficient products. -/
theorem parseval (x y : SkewMonoidAlgebra A G) :
    expect (x * adj y) = ∑ g ∈ x.support, x.coeff g * star (y.coeff g) := by
  simp [expect, coeff_mul_left, sum_def']

section Order
variable [PartialOrder A] [StarOrderedRing A]

theorem coefficient_bound (x : SkewMonoidAlgebra A G) (g : G) :
    x.coeff g * star (x.coeff g) ≤ expect (x * adj x) := by
  rw [parseval]
  by_cases hg : g ∈ x.support
  · exact Finset.single_le_sum (f := fun i => x.coeff i * star (x.coeff i))
      (fun i _ => mul_star_self_nonneg _) hg
  · have hz : x.coeff g = 0 := by simpa [mem_support_iff] using hg
    rw [hz, zero_mul]
    exact Finset.sum_nonneg fun _ _ => mul_star_self_nonneg _

theorem faithful (x : SkewMonoidAlgebra A G) : expect (x * adj x) = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext g
    have he := le_antisymm ((coefficient_bound x g).trans h.le) (mul_star_self_nonneg _)
    have hz := (CStarRing.star_mul_self_eq_zero_iff (star (x.coeff g))).mp (by simpa using he)
    simpa using hz
  · rintro rfl; simp [expect]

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

theorem bimodular (x : B) (a b : A) :
    M.E (M.j (single 1 a) * x * M.j (single 1 b)) = a * M.E x * b := by
  refine M.dense.induction_on x ?_ ?_
  · exact isClosed_eq (M.E.continuous.comp
      ((continuous_const.mul continuous_id).mul continuous_const))
      ((continuous_const.mul M.E.continuous).mul continuous_const)
  · intro y
    rw [← map_mul, ← map_mul, eval, eval, bimodule]

variable [PartialOrder A] [StarOrderedRing A]

theorem bound (x : B) (g : G) : M.c g x * star (M.c g x) ≤ M.E (x * star x) := by
  refine M.dense.induction_on x ?_ ?_
  · exact isClosed_le ((M.c g).continuous.mul (M.c g).continuous.star)
      (M.E.continuous.comp (continuous_id.mul continuous_id.star))
  · intro y
    rw [M.coeff, ← M.adjoint, ← map_mul, eval]
    exact coefficient_bound y g

/-- Faithfulness is equivalent to uniqueness of Fourier coefficients. -/
theorem faithful_iff :
    (∀ x : B, M.E (star x * x) = 0 → x = 0) ↔
    (∀ x : B, (∀ g, M.c g x = 0) → x = 0) := by
  constructor
  · intro hf x hx
    have hz (y : B) : M.E (x * star y) = 0 := by
      refine M.dense.induction_on y ?_ ?_
      · exact isClosed_eq (M.E.continuous.comp
          (continuous_const.mul continuous_id.star)) continuous_const
      · intro z
        induction z using SkewMonoidAlgebra.induction_on' with
        | add a b ha hb => rw [map_add, star_add, mul_add, map_add, ha, hb, add_zero]
        | single g a =>
          have pairing (w : B) : M.E (w * star (M.j (single g a))) = M.c g w * star a := by
            refine M.dense.induction_on w ?_ ?_
            · exact isClosed_eq (M.E.continuous.comp (continuous_id.mul continuous_const))
                ((M.c g).continuous.mul continuous_const)
            · intro t
              rw [← M.adjoint, ← map_mul, eval, adj_single, M.coeff]
              simp [expect]
          rw [pairing, hx, zero_mul]
    have := hf (star x) (by simpa using hz x)
    simpa using this
  · intro hs x hx
    suffices star x = 0 by simpa using this
    apply hs
    intro g
    have he := le_antisymm ((M.bound (star x) g).trans (by simpa using hx.le))
      (mul_star_self_nonneg _)
    have hz := (CStarRing.star_mul_self_eq_zero_iff (star (M.c g (star x)))).mp
      (by simpa using he)
    simpa using hz

variable [PartialOrder B] [StarOrderedRing B]
theorem positive {x : B} (hx : 0 ≤ x) : 0 ≤ M.E x := by
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hx
  exact (mul_star_self_nonneg _).trans (M.bound y 1)

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
theorem unital : M.E 1 = 1 := by
  simpa only [single_one_one, map_one] using M.retract 1

/-- Each Fourier coefficient, including the expectation, is contractive. -/
theorem norm_coeff_le (x : B) (g : G) : ‖M.c g x‖ ≤ ‖x‖ := by
  have mono : Monotone M.E := by
    intro a b hab
    have := M.positive (sub_nonneg.mpr hab)
    rwa [map_sub, sub_nonneg] at this
  have h : ‖M.E (x * star x)‖ ≤ ‖x * star x‖ := by
    have h1 := mono (IsSelfAdjoint.le_algebraMap_norm_self (a := x * star x)
      (.of_nonneg (mul_star_self_nonneg x)))
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul, M.unital,
        Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one] at h1
    exact (CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg _)
      (M.positive (mul_star_self_nonneg x))).mpr h1
  have hh := (CStarAlgebra.norm_le_norm_of_nonneg_of_le
    (mul_star_self_nonneg _) (M.bound x g)).trans h
  rw [CStarRing.norm_self_mul_star, CStarRing.norm_self_mul_star] at hh
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hh)

end FourierModel
end Completion
end BrownOzawa41
#print axioms BrownOzawa41.faithful
#print axioms BrownOzawa41.FourierModel.faithful_iff
#print axioms BrownOzawa41.FourierModel.positive
#print axioms BrownOzawa41.FourierModel.norm_coeff_le
#print axioms BrownOzawa41.FourierModel.bimodular
