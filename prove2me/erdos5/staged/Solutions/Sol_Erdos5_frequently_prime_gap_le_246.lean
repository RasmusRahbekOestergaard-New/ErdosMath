import Mathlib
import Theorems.Thm_BoundedPrimeGap_bounded_prime_gap_246_v2
import Definitions.Def_E5_Defs

open Filter Real
open scoped Topology
open Erdos5
theorem solution :
    ∃ᶠ m in Filter.atTop, Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m ≤ 246 := by
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨p, ⟨hp, q, hq, hpq, hqp⟩, hpN⟩ :=
    BoundedPrimeGap.bounded_prime_gap_246_v2.exists_gt (Nat.nth Nat.Prime N)
  have hmono : Monotone (Nat.nth Nat.Prime) := (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone
  have hcp : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have hcq : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  refine ⟨Nat.count Nat.Prime p, ?_, ?_⟩
  · by_contra h
    have := hmono (not_le.mp h).le
    rw [hcp] at this
    omega
  · have h1 : Nat.count Nat.Prime p + 1 ≤ Nat.count Nat.Prime q := by
      rw [← Nat.count_succ_eq_succ_count_iff.mpr hp]
      exact Nat.count_monotone _ hpq
    have h2 := hmono h1
    rw [hcq] at h2
    rw [hcp]
    omega
