import Mathlib

open Finset

namespace HollandLeinhardt

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `k`-subsets of the node set: the node sets of the `k`-subgraphs. -/
abbrev subsets (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) : Finset (Finset V) :=
  powersetCard k univ

/-- The ordered pairs `(K, L)` of `k`-subsets with exactly `j` nodes in common. -/
abbrev pairsWith (V : Type*) [Fintype V] [DecidableEq V] (k j : ℕ) :
    Finset (Finset V × Finset V) :=
  {p ∈ subsets V k ×ˢ subsets V k | #(p.1 ∩ p.2) = j}

end HollandLeinhardt
