import Mathlib
import Definitions.Def_TP_ThreePrimes_CircleShift
import Definitions.Def_TP_ThreePrimes_Vinogradov

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical

namespace ThreePrimes

/-- Index set of the major arcs: `1 ≤ q ≤ P`, `0 ≤ a < q`, `(a, q) = 1`. -/
def arcIdx (P : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 P).sigma fun q ↦ (range q).filter fun a ↦ Nat.Coprime a q

/-- The major arc around `a/q`, as a set of `j < M`. -/
noncomputable def arc (M N L : ℕ) (x : Σ _ : ℕ, ℕ) : Finset ℕ :=
  (range M).filter fun j ↦ distInt ((j : ℝ) / M - (x.2 : ℝ) / x.1) ≤ (L : ℝ) / N

/-- The minor arcs. -/
noncomputable def minor (M N L P : ℕ) : Finset ℕ :=
  (range M).filter fun j ↦ ∀ x ∈ arcIdx P, j ∉ arc M N L x

end ThreePrimes
