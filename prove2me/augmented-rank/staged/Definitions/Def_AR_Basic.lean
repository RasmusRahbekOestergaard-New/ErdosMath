import Mathlib

open Finset

namespace AugmentedRank

variable {n : ℕ}

/-- The exponent vector of the square-free monomial `∏_{i ∈ e} xᵢ`. -/
def ind (e : Finset (Fin n)) : Fin n → ℕ := fun i => if i ∈ e then 1 else 0

/-- The coordinatewise ceiling of half, `H(v)ᵢ = ⌈vᵢ / 2⌉`. -/
def half (v : Fin n → ℕ) : Fin n → ℕ := fun i => (v i + 1) / 2

variable (E : Finset (Finset (Fin n)))

/-- `x^a ∈ I^t`: some product of `t` generators of `I` (repetitions allowed) divides `x^a`. -/
def PowMem (t : ℕ) (a : Fin n → ℕ) : Prop :=
  ∃ P : Multiset (Finset (Fin n)), (∀ e ∈ P, e ∈ E) ∧ Multiset.card P = t ∧ (P.map ind).sum ≤ a

/-- `C` is a vertex cover (transversal) of the family `E`. -/
def IsCover (C : Finset (Fin n)) : Prop := ∀ e ∈ E, ∃ i ∈ e, i ∈ C

/-- `x^a ∈ I^(t)`: every vertex cover has `a`-weight at least `t`. -/
def SymbMem (t : ℕ) (a : Fin n → ℕ) : Prop :=
  ∀ C, IsCover E C → t ≤ ∑ i ∈ C, a i

variable {E}

lemma powMem_zero (a : Fin n → ℕ) : PowMem E 0 a :=
  ⟨0, by simp, by simp, by simp⟩

lemma PowMem.add {s t : ℕ} {a b : Fin n → ℕ} (h₁ : PowMem E s a) (h₂ : PowMem E t b) :
    PowMem E (s + t) (a + b) := by
  obtain ⟨P, hP, hc, hs⟩ := h₁
  obtain ⟨Q, hQ, hc', hs'⟩ := h₂
  refine ⟨P + Q, fun e he => ?_, by simp [hc, hc'], ?_⟩
  · rcases Multiset.mem_add.1 he with h | h
    exacts [hP e h, hQ e h]
  · simpa using add_le_add hs hs'

lemma PowMem.sum {ι : Type*} (S : Finset ι) (t : ι → ℕ) (b : ι → Fin n → ℕ)
    (h : ∀ i ∈ S, PowMem E (t i) (b i)) : PowMem E (∑ i ∈ S, t i) (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using powMem_zero (E := E) 0
  | insert j S hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Halving property: `x^{2b} ∈ I^{2q+1} ⇒ x^b ∈ I^{q+1}`. -/
def Halving (E : Finset (Finset (Fin n))) : Prop :=
  ∀ (q : ℕ) (b : Fin n → ℕ), PowMem E (2 * q + 1) (2 • b) → PowMem E (q + 1) b

end AugmentedRank
