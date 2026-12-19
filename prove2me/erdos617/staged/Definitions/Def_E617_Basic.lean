import Mathlib

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of neighbours of `v` in `W`. -/
def dg (v : V) (W : Finset V) : ℕ := ∑ w ∈ W, if G.Adj v w then 1 else 0

/-- Number of ordered adjacent pairs `(a, b)` with `a ∈ A`, `b ∈ B`. -/
def cr (A B : Finset V) : ℕ := ∑ a ∈ A, dg G a B

/-- Twice the number of edges inside `W`. -/
def P (W : Finset V) : ℕ := cr G W W

/-- `S` is independent. -/
def Indep (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y

/-- `S` is a clique. -/
def Clq (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y

/-- Every independent subset of `W` has at most `s` elements. -/
def AlphaLe (W : Finset V) (s : ℕ) : Prop := ∀ S ⊆ W, Indep G S → S.card ≤ s

/-- `W` contains a clique on six vertices. -/
def HasK6 (W : Finset V) : Prop := ∃ B ⊆ W, B.card = 6 ∧ Clq G B

/-- Every seven vertices of `W` span at most sixteen edges. -/
def Adm (W : Finset V) : Prop := ∀ S ⊆ W, S.card = 7 → P G S ≤ 32

variable {G}

end Erdos617
