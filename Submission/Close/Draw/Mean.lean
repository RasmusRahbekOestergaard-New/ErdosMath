import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Uniform finite averages specialized to real costs. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Draw
open Finset

variable {X Y : Type}

def ind (p : Prop) : ℝ := if p then 1 else 0
def avg (s : Finset X) (f : X → ℝ) := (∑ x ∈ s, f x) / s.card
def num (X : Type) [Fintype X] := (Fintype.card X : ℝ)

theorem nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num

theorem indicator (p : Prop) (q : Prop) :
    ind (p ∧ q) = ind p * ind q := by by_cases h : p <;> simp [ind,h]

theorem imply {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases e : p
  · simp [ind,e,h e]
  · rw [ind,if_neg e]
    exact nonneg _

theorem count (s : Finset X) (p : X → Prop) [DecidablePred p] :
    ∑ x ∈ s, ind (p x) = ((s.filter p).card : ℝ) := by
  rw [card_filter,Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : p x <;> simp [ind,h]

variable {s : Finset X} {f g : X → ℝ}

theorem agree (h : ∀ x ∈ s, f x = g x) : avg s f = avg s g :=
  congrArg (· / (s.card : ℝ)) (sum_congr rfl h)

theorem mono (h : ∀ x ∈ s, f x ≤ g x) : avg s f ≤ avg s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem nn (h : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ avg s f :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

theorem const (h : s.Nonempty) (c : ℝ) : avg s (fun _ => c) = c := by
  rw [avg,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (card_pos.mpr h)).ne']

theorem bound (h : s.Nonempty) {c : ℝ} (u : ∀ x ∈ s, f x ≤ c) : avg s f ≤ c :=
  (mono (g := fun _ => c) u).trans_eq (const h c)

theorem add (s : Finset X) (f g : X → ℝ) :
    avg s (fun x => f x + g x) = avg s f + avg s g := by
  rw [avg,sum_add_distrib,add_div] <;> rfl

theorem left (s : Finset X) (c : ℝ) (f : X → ℝ) :
    avg s (fun x => c * f x) = c * avg s f := by
  rw [avg,← mul_sum,mul_div_assoc] <;> rfl

theorem right (s : Finset X) (f : X → ℝ) (c : ℝ) :
    avg s (fun x => f x * c) = avg s f * c := by
  unfold avg
  rw [← sum_mul,div_mul_eq_mul_div]

theorem exchange (s : Finset X) (t : Finset Y) (f : X → Y → ℝ) :
    avg s (fun x => ∑ y ∈ t, f x y) = ∑ y ∈ t, avg s (fun x => f x y) := by
  unfold avg
  rw [sum_comm,← sum_div]

theorem swap (s : Finset X) (t : Finset Y) (f : X → Y → ℝ) :
    avg s (fun x => avg t (f x)) = avg t (fun y => avg s (fun x => f x y)) := by
  unfold avg
  rw [← sum_div,← sum_div,sum_comm,div_div,div_div,mul_comm]

theorem point (s : Finset X) (x : X) (h : x ∈ s) :
    avg s (fun y => ind (y = x)) = 1 / (s.card : ℝ) := by
  unfold avg
  simp [ind,h]

theorem sample {c : ℝ} (h : s.Nonempty) (u : avg s f ≤ c) : ∃ x ∈ s, f x ≤ c := by
  by_contra! a
  have l := sum_lt_sum_of_nonempty h (f := fun _ => c) a
  rw [sum_const,nsmul_eq_mul,mul_comm] at l
  exact (not_le.mpr ((lt_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr h))).mpr l)) u

variable [Fintype X] [Fintype Y]

theorem num_pos (X : Type) [Fintype X] [Nonempty X] : 0 < num X :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem num_mul (X Y : Type) [Fintype X] [Fintype Y] : num (X × Y) = num X * num Y := by
  rw [num,Fintype.card_prod,Nat.cast_mul] <;> rfl

theorem all (f : X → ℝ) : avg univ f = (∑ x, f x) / num X := by rw [avg,card_univ] <;> rfl

theorem atom (x : X) : avg univ (fun y => ind (y = x)) = 1 / num X := by
  rw [point _ _ (mem_univ x),card_univ] <;> rfl

theorem reindex (e : X ≃ Y) (f : Y → ℝ) : avg univ (fun x => f (e x)) = avg univ f := by
  rw [avg,avg,e.sum_comp,card_univ,card_univ,Fintype.card_congr e]

theorem prod (f : X × Y → ℝ) :
    avg univ f = avg univ (fun x => avg univ (fun y => f (x,y))) := by
  simp only [all,Fintype.sum_prod_type,num_mul,← sum_div,div_div]
  rw [mul_comm (num X)]

end Close.Draw
