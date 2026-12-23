import Mathlib

theorem GroupTheoryExtra.exists_not_isCyclic_of_not_coprime_totient {n : ℕ} (hn : 0 < n) (h : ¬ n.Coprime (Nat.totient n)) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), Nat.card G = n ∧ ¬ IsCyclic G := by sorry
