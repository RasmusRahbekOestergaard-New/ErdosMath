import Mathlib
import Definitions.Def_EH_DirichletSeriesBounds

open Finset Filter Topology

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

/-- **Siegel's theorem** (a statement; proved in `SiegelTheorem.lean`, `siegel`): for every `ε > 0` there is `c > 0` such
that `L(1, χ) ≥ c q^{-ε}` for every real non-principal character `χ` mod `q`. -/
def SiegelStatement : Prop :=
  ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ ≠ 1 → χ ^ 2 = 1 → c * (q : ℝ) ^ (-ε) ≤ ‖DirichletCharacter.LFunction χ 1‖

end ElliottHalberstam
