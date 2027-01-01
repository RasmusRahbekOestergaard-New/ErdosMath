import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Exact cyclic convolution, using distinct rational nodes. This works for
composite p as well. No roots of unity or floating-point comparisons. -/
noncomputable section
open scoped Classical
namespace Close.Tensor

def delta {A : Type} (x y : A) : ℚ := if x = y then 1 else 0

@[simp] theorem delta_self {A : Type} (x : A) : delta x x = 1 := by simp [delta]

theorem delta_prod {A B : Type} (x y : A × B) :
    delta x y = delta x.1 y.1 * delta x.2 y.2 := by
  simp only [delta, Prod.ext_iff]
  split_ifs <;> simp_all

theorem delta_pi {A I : Type} [Fintype I] (x y : I → A) :
    delta x y = ∏ i, delta (x i) (y i) := by
  by_cases e : x = y
  · subst y
    simp
  · have h : ¬ ∀ i, x i = y i := fun a => e (funext a)
    obtain ⟨i, hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show delta (x i) (y i) = 0 by
      simp [delta, hi])]
    simp [delta, e]

theorem delta_select {A : Type} [Fintype A] (x : A) (a : A → ℚ) :
    ∑ y, delta y x * a y = a x := by simp [delta]

theorem select_delta {A : Type} [Fintype A] (x : A) (a : A → ℚ) :
    ∑ y, a y * delta x y = a x := by simp [delta]

/-- Explicit matrices for the two evaluation maps and the shared inverse.
Their correctness is a field of the object, constructed below. -/
structure Transform (A F : Type) [Add A] [Fintype F] where
  eval : F → A → ℚ
  decode : A → F → ℚ
  law : ∀ x y z, ∑ f, decode z f * eval f x * eval f y = delta (x+y) z

namespace Transform

variable {A B F G I : Type} [Add A] [Add B] [Fintype F] [Fintype G]

def pair (u : Transform A F) (v : Transform B G) : Transform (A × B) (F × G) where
  eval f x := u.eval f.1 x.1 * v.eval f.2 x.2
  decode z f := u.decode z.1 f.1 * v.decode z.2 f.2
  law x y z := by
    rw [Fintype.sum_prod_type, delta_prod, (show (x+y).1 = x.1+y.1 by rfl),
      (show (x+y).2 = x.2+y.2 by rfl),
      ← u.law, ← v.law, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def power (u : Transform A F) (I : Type) [Fintype I] [DecidableEq I] : Transform (I → A) (I → F) where
  eval f x := ∏ i, u.eval (f i) (x i)
  decode z f := ∏ i, u.decode (z i) (f i)
  law x y z := by
    rw [delta_pi]
    simp only [Pi.add_apply, ← u.law]
    rw [Fintype.prod_sum]
    simp only [Finset.prod_mul_distrib]

def node {n : ℕ} (j : Fin n) : ℚ := (j.val : ℚ) + 1

theorem inj (n : ℕ) : Function.Injective (node (n := n)) := by
  intro i j e
  unfold node at e
  have eq : (i.val : ℚ) = j.val := add_right_cancel e
  apply Fin.ext
  exact_mod_cast eq

def inv {n : ℕ} (i j : Fin n) : ℚ := (Matrix.vandermonde (node (n := n)))⁻¹ i j

theorem inverse {n : ℕ} (k i : Fin n) :
    ∑ f, inv k f * node f ^ i.val = if k = i then 1 else 0 := by
  have det := Matrix.det_vandermonde_ne_zero_iff.mpr (inj n)
  have h := Matrix.nonsing_inv_mul (Matrix.vandermonde (node (n := n)))
    (isUnit_iff_ne_zero.mpr det)
  have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M k i) h
  simpa only [Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.one_apply, inv] using e

abbrev Freq (p : ℕ) := Fin (2*p-1)

def back {p : ℕ} [NeZero p] (z : ZMod p) (f : Freq p) : ℚ :=
  ∑ k : Freq p, delta (k.val : ZMod p) z * inv k f

theorem decode_power {p : ℕ} [NeZero p] (z : ZMod p) (e : Freq p) :
    ∑ f, back z f * node f ^ e.val = delta (e.val : ZMod p) z := by
  unfold back
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, inverse]
  simp

def cyclic (p : ℕ) [NeZero p] : Transform (ZMod p) (Freq p) where
  eval f x := node f ^ x.val
  decode := back
  law x y z := by
    have hx := x.val_lt
    have hy := y.val_lt
    let e : Freq p := ⟨x.val+y.val, by omega⟩
    have h : (e.val : ZMod p) = x + y := by
      simp only [e, Nat.cast_add, ZMod.natCast_zmod_val]
    simp only [mul_assoc, ← pow_add]
    exact (decode_power z e).trans (congrArg (fun u => delta u z) h)

abbrev Digits (p d : ℕ) := Fin d → ZMod p
abbrev Frequencies (p d : ℕ) := Fin d → Freq p

def digits (p d : ℕ) [NeZero p] : Transform (Digits p d) (Frequencies p d) :=
  (cyclic p).power (Fin d)

theorem frequency_count (p d : ℕ) :
    Fintype.card (Frequencies p d) = (2*p-1)^d := by
  simp [Frequencies, Freq, Fintype.card_fun]

end Transform
end Close.Tensor
