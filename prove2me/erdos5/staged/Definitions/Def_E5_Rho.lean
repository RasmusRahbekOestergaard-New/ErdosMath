import Mathlib

open Finset

namespace Erdos5

/-- The completely multiplicative function with `ρ(p) = 1` for `p ∣ d` and `ρ(p) = 2`
otherwise. -/
noncomputable def rho (d m : ℕ) : ℝ :=
  m.factorization.prod fun p k => (if p ∣ d then (1 : ℝ) else 2) ^ k

theorem rho_one (d : ℕ) : rho d 1 = 1 := by simp [rho]

theorem rho_mul (d : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    rho d (a * b) = rho d a * rho d b := by
  unfold rho
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

theorem rho_prime (d : ℕ) {p : ℕ} (hp : p.Prime) :
    rho d p = if p ∣ d then 1 else 2 := by
  unfold rho
  rw [hp.factorization, Finsupp.prod_single_index]
  · rw [pow_one]
  · exact pow_zero _

end Erdos5
