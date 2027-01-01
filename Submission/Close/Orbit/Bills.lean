import Submission.Close.Orbit.Pay
import Mathlib.Data.Nat.Prime.Infinite

/-! No mask-count hypothesis. For each sufficiently large prime
there are arbitrarily large period-compatible blocks and actual
placements with both raw budgets. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Close.Orbit
open Close.Physical Close.Physical.Nine Finset
open Shape
open Word3.Orbit
open scoped BigOperators
open scoped Classical
open Close.Space Close.Assign.Place
set_option synthInstance.maxSize 8192
open Face.LogBounds Close.Histogram.Rates BOne.Flag

variable {p a k : ℕ} [Fact p.Prime]
open Filter

theorem expenses (hp : Long p) (h : Close.Space.multiplicity p a = 216*k)
    (pay : extra p a ≤ cost p a 100) {D : Roll p a k} (u : Good D) :
    Placement.Bills (order h D) (action D (split p a)) := by
  constructor
  · rw [plan_order]
    exact absorb (z := 900000000000000000) hp pay (by decide)
      (by norm_num) (by decide) (left_bound h u)
  · rw [plan_order]
    exact absorb (z := 1870360948909000000) hp pay (by decide)
      (by norm_num [Face.Final.raw]) (by decide) (right_bound h u)

theorem pair (hp : Long p) (ha : 0 < a) (hd : 216 ∣ a)
    (pay : extra p a ≤ cost p a 100) :
    ∃ (L : Placement.Layout p a) (μ : Placement.Action p a), Placement.Bills L μ := by
  have e : 216 ∣ Close.Space.multiplicity p a :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  obtain ⟨k,h⟩ := e
  have hk : 0 < k := by
    have u : 0 < Close.Space.multiplicity p a := Nat.mul_pos (Nat.mul_pos (by decide) ha)
      (Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt)
    rw [h] at u
    omega
  letI : Nonempty (Sites p a) := Fintype.card_pos_iff.mp (by
    rw [actual_sites h]
    exact Nat.mul_pos (by decide) hk)
  obtain ⟨D,u⟩ := choice (X := Axis p a) (T := Tag p a) hk (actual_sites h)
  exact ⟨_,_,expenses hp h pay u⟩

theorem arbitrarily_large (hp : Long p) (N : ℕ) :
    ∃ a, N ≤ a ∧ 0 < a ∧ Enough p a ∧
      ∃ (L : Placement.Layout p a) (μ : Placement.Action p a), Placement.Bills L μ := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((paid p).and (enough hp.wide))
  let a := (216*10^10)*(N+n+1)
  have large : N ≤ a ∧ n ≤ a ∧ 0 < a := by unfold a; omega
  have ht : 216*10^10 ∣ a := dvd_mul_right _ _
  obtain ⟨x,y⟩ := hn a large.2.1
  exact ⟨a,large.1,large.2.2,y ((dvd_mul_left _ _).trans ht),
    pair hp large.2.2 ((dvd_mul_right _ _).trans ht) x⟩

theorem log_prime (N L : ℕ) : ∃ p, N ≤ p ∧ Nat.Prime p ∧ L ≤ p.log2 := by
  obtain ⟨p,h,u⟩ := Nat.exists_infinite_primes (max N (2^L))
  exact ⟨p,(le_max_left ..).trans h,u,(Nat.le_log2 u.pos.ne').mpr ((le_max_right ..).trans h)⟩

theorem prime (N : ℕ) : ∃ p, N ≤ p ∧ Nat.Prime p ∧ Long p :=
  log_prime N 10000000000000000

end Close.Orbit
