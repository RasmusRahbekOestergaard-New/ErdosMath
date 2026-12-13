import Mathlib
import Definitions.Def_EH_LargeSieve

open Finset

namespace ElliottHalberstam

/-- The pairs `(q, b)` with `1 ≤ q ≤ Q`, `0 ≤ b < q`, `(b, q) = 1`. -/
def fareyIndex (Q : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 Q).sigma fun q ↦ {b ∈ range q | Nat.Coprime b q}

/-- The point `−b/q` attached to the pair `(q, b)`. -/
noncomputable def fareyPoint (p : Σ _ : ℕ, ℕ) : ℝ := -(p.2 : ℝ) / p.1

section zmod

variable {q : ℕ} [NeZero q]

end zmod

end ElliottHalberstam
