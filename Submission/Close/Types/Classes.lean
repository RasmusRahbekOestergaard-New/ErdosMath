import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integral histograms on a collection of independent sites. Every
site in the same class uses the same distribution. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Types
open Finset Function

variable {I S K : Type} [Fintype I] (g : I → S) (w : S → K → ℝ)

def block (s : S) : Finset I := univ.filter (fun i => g i = s)

def hist (x : I → K) (s : S) (a : K) :=
  ((block g s).filter (fun i => x i = a)).card

def mass (x : I → K) := ∏ i, w (g i) (x i)

def move (h : S → K → ℕ) (s : S) (a b : K) (t : S) (j : K) :=
  (h t j - (if s = t ∧ a = j then 1 else 0)) + (if s = t ∧ b = j then 1 else 0)

theorem histogram (x : I → K) (s : S) (a : K) :
    hist g x s a = ∑ i, if g i = s ∧ x i = a then 1 else 0 := by
  rw [hist,block,filter_filter,card_filter]

theorem moved (x : I → K) (i : I) (b : K) :
    hist g (update x i b) = move (hist g x) (g i) (x i) b := by
  funext t j
  rw [histogram,move,histogram,← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase univ (fun u => if g u = t ∧ x u = j then 1 else 0) (mem_univ i)]
  have e : (∑ u ∈ univ.erase i, if g u = t ∧ update x i b u = j then 1 else 0 : ℕ) =
      ∑ u ∈ univ.erase i, if g u = t ∧ x u = j then 1 else 0 := by
    exact sum_congr rfl fun u h => by rw [update_of_ne (mem_erase.mp h).1]
  rw [update_self,e,Nat.add_sub_cancel_left,add_comm]

theorem change_one (x : I → K) (i : I) (b : K) :
    mass g w x * w (g i) b = mass g w (update x i b) * w (g i) (x i) := by
  have e : (∏ u ∈ univ.erase i, w (g u) (update x i b u)) =
      ∏ u ∈ univ.erase i, w (g u) (x u) :=
    prod_congr rfl fun u h => by rw [update_of_ne (mem_erase.mp h).1]
  unfold mass
  rw [← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase univ (fun u => w (g u) (update x i b u)) (mem_univ i),update_self,e]
  ring

theorem mass_nn (hw : ∀ s k, 0 ≤ w s k) (x : I → K) : 0 ≤ mass g w x :=
  prod_nonneg fun _ _ => hw _ _

variable [Fintype K]

theorem size (x : I → K) (s : S) : ∑ a, hist g x s a = (block g s).card :=
  (card_eq_sum_card_fiberwise (f := x) (fun _ _ => mem_univ _)).symm

def fiber (h : S → K → ℕ) := univ.filter (fun x : I → K => hist g x = h)

def prob (h : S → K → ℕ) := ∑ x ∈ fiber g h, mass g w x

theorem prob_nn (hw : ∀ s k, 0 ≤ w s k) (h : S → K → ℕ) : 0 ≤ prob g w h :=
  sum_nonneg fun _ _ => mass_nn g w hw _

def slice (h : S → K → ℕ) (i : I) (a : K) :=
  (fiber g h).filter (fun x => x i = a)

theorem incidence (h : S → K → ℕ) (s : S) (a : K) :
    ∑ i ∈ block g s, ∑ x ∈ slice g h i a, mass g w x = prob g w h * (h s a : ℝ) := by
  unfold slice prob
  simp_rw [sum_filter]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact congrArg (fun n : ℕ => mass g w x * n) (congrFun (congrFun (mem_filter.mp hx).2 s) a)

end Close.Types
