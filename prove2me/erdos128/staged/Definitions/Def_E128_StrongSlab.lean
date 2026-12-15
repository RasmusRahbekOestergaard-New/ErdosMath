import Mathlib
import Definitions.Def_E128_Slab

namespace Erdos128.Slab

open Finset

noncomputable section

/-- Adjacency in `C₅`. -/
def cycAdj (a b : Fin 5) : Prop := b = a + 1 ∨ a = b + 1

instance (a b : Fin 5) : Decidable (cycAdj a b) := by unfold cycAdj; infer_instance

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Weight that the fold `f` sends to position `j`. -/
def mass (f : V → Fin 5) (x : V → ℝ) (j : Fin 5) : ℝ := ∑ v, if f v = j then x v else 0

/-- Weight of the edges with both ends folded into `used` that `f` does not send to edges of
`C₅` (each edge counted once). -/
def badIn (f : V → Fin 5) (used : Finset (Fin 5)) (x : V → ℝ) : ℝ :=
  (∑ u, ∑ v, if G.Adj u v ∧ ¬ cycAdj (f u) (f v) ∧ f u ∈ used ∧ f v ∈ used then x u * x v
    else 0) / 2

variable {G}

/-- Weight of the two full classes `i, i+2` of the fold `f`. -/
def pairW (f : V → Fin 5) (x : V → ℝ) (i : Fin 5) : ℝ := mass f x i + mass f x (i + 2)

/-- Feasibility of the ten halves: for each target `i`, the missing weight `1/2 - P_i` is
nonnegative and fits into each of the classes `i+3`, `i+4`. -/
def Feasible (π : Fin 5 → V → Fin 5) (x : V → ℝ) : Prop :=
  ∀ i, 0 ≤ 1 / 2 - pairW (π i) x i ∧ 1 / 2 - pairW (π i) x i ≤ mass (π i) x (i + 3) ∧
    1 / 2 - pairW (π i) x i ≤ mass (π i) x (i + 4)

variable (G) in
/-- Average weight of the bad edges inside the ten halves. -/
def Bbar (π : Fin 5 → V → Fin 5) (x : V → ℝ) : ℝ :=
  (∑ i, (badIn G (π i) {i, i + 2, i + 3} x + badIn G (π i) {i, i + 2, i + 4} x)) / 10

/-- Fold position with a lean `s`: the candidate positions are tried in the order `i`, `i+2`
(both possible: the lean decides), `i+1`, `i+3`, `i+4`. -/
def pos2 (S : Finset (Fin 5)) (i : Fin 5) (s : Bool) : Fin 5 :=
  if i ∈ cand S ∧ i + 2 ∈ cand S then (if s then i else i + 2)
  else if i ∈ cand S then i else if i + 2 ∈ cand S then i + 2
  else if i + 1 ∈ cand S then i + 1 else if i + 3 ∈ cand S then i + 3 else i + 4

variable (G) in
/-- The fold for target `i` with leans `σ`. -/
def lfold (c : Fin 5 → V) (σ : V → Bool) (i : Fin 5) (v : V) : Fin 5 :=
  if v ∈ cyc c then Function.invFun c v else pos2 (nbrs G c v) i (σ v)

variable (G) in
/-- `ε* = x(singles) + 3·x(free)`. -/
def epsStar (c : Fin 5 → V) (x : V → ℝ) : ℝ :=
  ∑ v ∈ U G c, (if (nbrs G c v).card = 0 then 3 else 1) * x v

end

end Erdos128.Slab
