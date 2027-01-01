import Submission.Close.Cover.Scatter

/-! One common projection suffices for the three roles. Penalize
only collisions of distinct field vectors. Distinct positions with
the same value never make a bucket bad. -/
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

def place (i : Fin n) := project r j (x i)

def error (i : Fin n) : ℕ :=
  ∑ k, atom r j (x i - x k) (Ink.distance (x i - x k))

theorem error_bound (i : Fin n) : error x r j i ≤ n*s := by
  unfold error
  calc
    _ ≤ ∑ _k : Fin n, s := sum_le_sum fun _ _ => by
      unfold atom
      split
      · exact Ink.dist_bound _
      · exact Nat.zero_le _
    _ = _ := by simp

theorem mean_error (i : Fin n) (t : Fin b) :
    MeanBound p 1 (error x r t.val i)
      (fun a => error x (Function.update r t a) (t.val+1) i) := by
  unfold error
  exact MeanBound.sum _ _ _ fun _ _ => FilterRows.mean _ _ _ _ (Ink.dist_zero _).mpr

theorem same_key {i k : Fin n} (ok : error x r j i = 0)
    (eq : place x r j i = place x r j k) : x i = x k := by
  have bound : atom r j (x i - x k) (Ink.distance (x i - x k)) ≤ error x r j i :=
    single_le_sum (f := fun k => atom r j (x i - x k) (Ink.distance (x i - x k)))
      (fun _ _ => Nat.zero_le _) (mem_univ k)
  have h : project r j (x i - x k) = 0 := by rw [map_sub,sub_eq_zero]; exact eq
  rw [ok,atom,if_pos h] at bound
  exact sub_eq_zero.mp ((Ink.dist_zero _).mp (Nat.eq_zero_of_le_zero bound))

def score (b : ℕ) (w : Fin n → ℕ) : FilterRows.Cost p s b :=
  fun r j => ∑ i, w i * error x r j i

theorem balanced (b : ℕ) (w : Fin n → ℕ) : Good (score x b w) := by
  intro r i
  unfold score
  exact MeanBound.sum _ _ _ fun v _ => (mean_error x r v i).scale (w v)

def pick (b : ℕ) (w : Fin n → ℕ) := FilterRows.select (score x b w)

theorem price (b : ℕ) (w : Fin n → ℕ) :
    score x b w (pick x b w) b * p^b ≤ 2^b * ((∑ i, w i) * (n*s)) := by
  refine (FilterRows.bound (balanced x b w)).trans (Nat.mul_le_mul_left _ ?_)
  rw [sum_mul,score]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (error_bound x _ _ i)

def scale (u : ℕ) (w : Fin n → ℕ) (i : Fin n) := w i * (1 + u^2 * error x r j i)

theorem unchanged (u : ℕ) (w : Fin n → ℕ) (i : Fin n) : w i ≤ scale x r j u w i :=
  Nat.le_mul_of_pos_right _ (by omega)

theorem raised_weight (u : ℕ) (w : Fin n → ℕ) {i : Fin n} (h : error x r j i ≠ 0) :
    u^2*w i ≤ scale x r j u w i := by
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)).trans
    (Nat.le_add_left ..))

def advance (b u : ℕ) (w : Fin n → ℕ) := scale x (pick x b w) b u w

theorem grow {u : ℕ} (w : Fin n → ℕ) (fit : u^2 * 2^b * (n*s) ≤ p^b) :
    ∑ i, advance x b u w i ≤ 2 * ∑ i, w i := by
  have e : u^2 * score x b w (pick x b w) b ≤ ∑ i, w i := by
    apply le_of_mul_le_mul_right _ (pow_pos (Fact.out : p.Prime).pos b)
    rw [mul_assoc]
    calc
      _ ≤ _ := Nat.mul_le_mul_left _ (price x b w)
      _ = (∑ i, w i) * (u^2*2^b*(n*s)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ fit
  have h (i) : advance x b u w i = w i + u^2 * (w i * error x (pick x b w) b i) := by
    unfold advance scale
    ring
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum,two_mul]
  exact Nat.add_le_add le_rfl e

end Cover
end Close.Outer
