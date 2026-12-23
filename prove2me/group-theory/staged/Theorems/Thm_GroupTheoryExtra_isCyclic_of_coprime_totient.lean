import Mathlib

theorem GroupTheoryExtra.isCyclic_of_coprime_totient {G : Type*} [Group G] [Finite G]
    (h : (Nat.card G).Coprime (Nat.totient (Nat.card G))) : IsCyclic G := by sorry
