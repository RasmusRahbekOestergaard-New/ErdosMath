import Mathlib
import Definitions.Def_E617_Pairs
import Definitions.Def_E617_Brooks

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

/-- Brooks's theorem, the case needed here: a `K₇`-free graph on 37 vertices with maximum degree at
most six has an independent set of size seven. -/
def BrooksSix : Prop :=
  ∀ (G : SimpleGraph (Fin 37)) [DecidableRel G.Adj], G.CliqueFree 7 → (∀ v, G.degree v ≤ 6) →
    ∃ s : Finset (Fin 37), s.card = 7 ∧ G.IsIndepSet (s : Set (Fin 37))

/-- The statement of Erdős Problem 617 for `r` colours. -/
def Statement (r : ℕ) : Prop :=
  ∀ χ : Sym2 (Fin (r ^ 2 + 1)) → Fin r, ∃ S : Finset (Fin (r ^ 2 + 1)), S.card = r + 1 ∧
    ∃ c : Fin r, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ s(x, y) ≠ c

/-- The graph of colour `c`. -/
def colourGraph {n k : ℕ} (χ : Sym2 (Fin n) → Fin k) (c : Fin k) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ χ s(x, y) = c
  symm := ⟨fun x y (h : x ≠ y ∧ χ s(x, y) = c) =>
    (⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩ : y ≠ x ∧ χ s(y, x) = c)⟩
  loopless := ⟨fun x (h : x ≠ x ∧ χ s(x, x) = c) => h.1 rfl⟩

lemma colourGraph_adj {n k : ℕ} (χ : Sym2 (Fin n) → Fin k) (c : Fin k) (x y : Fin n) :
    (colourGraph χ c).Adj x y ↔ x ≠ y ∧ χ s(x, y) = c := Iff.rfl

instance {n k : ℕ} (χ : Sym2 (Fin n) → Fin k) (c : Fin k) :
    DecidableRel (colourGraph χ c).Adj :=
  fun x y => decidable_of_iff _ (colourGraph_adj χ c x y).symm

section colouring

variable {n k : ℕ} (χ : Sym2 (Fin n) → Fin k)

end colouring

end Erdos617
