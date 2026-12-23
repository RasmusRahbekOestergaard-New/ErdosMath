import Mathlib

theorem GroupTheoryExtra.isCyclic_of_card_eq_prime_mul_prime {G : Type*} [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (h : ¬ p ∣ q - 1) (hG : Nat.card G = p * q) :
    IsCyclic G := by sorry
