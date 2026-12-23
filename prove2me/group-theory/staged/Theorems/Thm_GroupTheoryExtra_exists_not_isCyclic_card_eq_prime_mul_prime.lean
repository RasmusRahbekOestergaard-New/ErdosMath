import Mathlib

theorem GroupTheoryExtra.exists_not_isCyclic_card_eq_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q - 1) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), Nat.card G = p * q ∧ ¬ IsCyclic G := by sorry
