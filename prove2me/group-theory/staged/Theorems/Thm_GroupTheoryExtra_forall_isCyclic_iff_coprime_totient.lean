import Mathlib

theorem GroupTheoryExtra.forall_isCyclic_iff_coprime_totient {n : ℕ} (hn : 0 < n) :
    (∀ (G : Type) [Group G] [Finite G], Nat.card G = n → IsCyclic G) ↔ n.Coprime (Nat.totient n) := by sorry
