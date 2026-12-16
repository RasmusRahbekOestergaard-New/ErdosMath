import Mathlib

open Finset
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem Erdos1182.greedy_isContained (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj]
    (rank : V → ℕ) (b d : ℕ)
    (hrank : ∀ u v, G.Adj u v → rank u ≠ rank v)
    (hback : ∀ v, (univ.filter (fun w => G.Adj v w ∧ rank w < rank v)).card ≤ b)
    (hnon : ∀ x, (univ.filter (fun y => y ≠ x ∧ ¬ H.Adj x y)).card ≤ d)
    (hcard : Fintype.card V + b * d ≤ Fintype.card W) :
    G.IsContained H := by sorry
