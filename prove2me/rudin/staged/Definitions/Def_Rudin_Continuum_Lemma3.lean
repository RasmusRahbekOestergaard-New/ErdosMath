import Mathlib
import Definitions.Def_Rudin_Continuum_L3Step
import Definitions.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

set_option linter.unusedSectionVars false

section final

variable {A B : Set E} {U : Section Q} {r : ℝ} {Ω : ℕ → ℝ × ℝ} {f : ℕ → St}

/-- The points of the plane, in the coordinates of `U`, to the left of the leaves. -/
def PD (U : Section Q) (r : ℝ) (f : ℕ → St) : Set (ℝ × ℝ) :=
  {p | p ∈ Islice (base planeHomeomorph) (U.k + 1) ∧
    (p.1 < U.i + r ∨ ∃ n, ∃ β ∈ (f n).L, p.1 < β.a ∧ p.2 ∈ β.C)}

/-- The separating set. -/
def TT (U : Section Q) (r : ℝ) (f : ℕ → St) : Set E :=
  closure ((stage U.k).φ '' PD U r f) \ (stage U.k).φ '' PD U r f

variable (hr : 0 < r) (hI : ∀ n, Inv A B U r Ω (f n)) (hR : ∀ n, Rel (f n) (f (n + 1)))
include hr hI hR

end final

end Plane

end

end Erdos910.Rudin
