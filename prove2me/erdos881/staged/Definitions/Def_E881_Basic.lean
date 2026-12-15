import Mathlib

open Filter

namespace Erdos881

/-- `n` is a sum of exactly `k` elements of `A` (repetitions allowed). -/
def IsSumOf (A : Set ℕ) (k n : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i, f i ∈ A) ∧ ∑ i, f i = n

/-- `A` is an asymptotic additive basis of order `k`: all but finitely many natural numbers are
sums of exactly `k` elements of `A`. -/
def IsAsymptoticAddBasisOfOrder (A : Set ℕ) (k : ℕ) : Prop :=
  ∀ᶠ n in cofinite, IsSumOf A k n

/-- The minimality notion of Problem 881, as in `formal-conjectures`. -/
def IsMinimalAsymptoticAddBasisOfOrder (k : ℕ) (A : Set ℕ) : Prop :=
  IsAsymptoticAddBasisOfOrder A k ∧
    ∀ ⦃B : Set ℕ⦄, B ⊆ A → B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \ B) k

/-- The statement of Problem 881, as `erdos_881` in `formal-conjectures` (there it is negated). -/
def Statement : Prop :=
  ∀ (k : ℕ) (A : Set ℕ), IsMinimalAsymptoticAddBasisOfOrder k A →
    ∃ (B : Set ℕ), B ⊆ A ∧ B.Infinite ∧ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1)

end Erdos881
