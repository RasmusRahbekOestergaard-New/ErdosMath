import Mathlib
import Definitions.Def_E488_Counting

open Finset Real

open scoped Classical

namespace Erdos488

/-- `F T Z = Σ_{u smooth, T < u ≤ Z} 1/u`. -/
noncomputable def F (T Z : ℕ) : ℝ := ∑ u ∈ Ioc T Z with u ∈ S, (1 / (u : ℝ))

end Erdos488
