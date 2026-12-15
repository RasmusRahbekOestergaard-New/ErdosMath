import Mathlib

namespace Erdos128

open SimpleGraph

/-- Every vertex set of size at least `⌊n/2⌋` induces more than `n²/50` edges. -/
def DenseOnHalves {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
    50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2

/-- Erdős Problem 128, exactly as stated in formal-conjectures. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3

end Erdos128
