import Submission.Close.Tensor.Block
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Segment each individual header fiber. There is no average-load
assumption, and even the empty fibers are accounted for. -/
noncomputable section
open scoped Classical
namespace Close.Segments
open Finset

variable {A P : Type} [Fintype A] (h : A → P) {B : ℕ}

def count (p : P) := Fintype.card {a // h a = p}

def number (p : P) (a : A) : ℕ :=
  if e : h a = p then (Fintype.equivFin {x // h x = p} ⟨a,e⟩).val else 0

theorem number_lt (a : A) : number h (h a) a < count h (h a) := by
  unfold number count
  rw [dif_pos rfl]
  exact Fin.isLt _

theorem number_inj {a b : A} (eq : h a = h b)
    (hn : number h (h a) a = number h (h b) b) : a = b := by
  rw [eq] at hn
  unfold number at hn
  rw [dif_pos eq, dif_pos rfl] at hn
  exact congrArg Subtype.val ((Fintype.equivFin {x // h x = h b}).injective (Fin.ext hn))

abbrev Part (B : ℕ) := Σ p : P, Fin (count h p / B + 1)

def locate (pos : 0 < B) (a : A) : Part h B × Fin B :=
  let i := number h (h a) a
  (⟨h a, ⟨i/B, Nat.lt_succ_of_le (Nat.div_le_div_right (number_lt h a).le)⟩⟩,
   ⟨i%B, Nat.mod_lt i pos⟩)

@[simp] theorem locate_head (pos : 0 < B) (a : A) : (locate h pos a).1.1 = h a := rfl

theorem injective (pos : 0 < B) : Function.Injective (locate h pos) := by
  intro a b e
  have he : h a = h b := congrArg (fun q : Part h B × Fin B => q.1.1) e
  have div : number h (h a) a / B = number h (h b) b / B :=
    congrArg (fun q : Part h B × Fin B => q.1.2.val) e
  have rem : number h (h a) a % B = number h (h b) b % B :=
    congrArg (fun q : Part h B × Fin B => q.2.val) e
  apply number_inj h he
  calc
    number h (h a) a = _ := (Nat.mod_add_div _ B).symm
    _ = _ := by rw [div, rem, Nat.mod_add_div]

variable [Fintype P]

theorem total : ∑ p, count h p = Fintype.card A := by
  have hh := Fintype.card_congr (Equiv.sigmaFiberEquiv h)
  rw [Fintype.card_sigma] at hh
  exact hh

theorem parts (B : ℕ) :
    Fintype.card (Part h B) * B ≤ Fintype.card A + Fintype.card P * B := by
  calc
    _ = ∑ p, (count h p / B + 1) * B := by
      simp only [Part, Fintype.card_sigma, Fintype.card_fin, sum_mul]
    _ ≤ ∑ p, (count h p + B) := by
      refine sum_le_sum fun p _ => ?_
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    _ = _ := by simp [sum_add_distrib, total]

theorem width (pos : 0 < B) :
    Fintype.card (Part h B) ≤ Fintype.card A / B + Fintype.card P := by
  have b := parts h B
  by_cases le : Fintype.card (Part h B) ≤ Fintype.card P
  · exact le.trans (Nat.le_add_left ..)
  · have ht : (Fintype.card (Part h B) - Fintype.card P) * B ≤ Fintype.card A := by
      rw [Nat.sub_mul]
      omega
    have := (Nat.le_div_iff_mul_le pos).2 ht
    omega

end Close.Segments
