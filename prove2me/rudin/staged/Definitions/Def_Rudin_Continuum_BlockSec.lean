import Mathlib
import Definitions.Def_Rudin_Continuum_Boxes

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section block

variable (U : Section Q) {d : ℕ} {pc : Piece}
  (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc)

/-- The block of links `l₁, …, l₂` of a piece of the chart of `U`. -/
def blockSection (l₁ l₂ : ℕ) (h1 : pc.c ≤ l₁) (h12 : l₁ ≤ l₂) (h2 : l₂ + 1 ≤ pc.e) :
    Section Q where
  k := U.k + d
  i := l₁
  j := l₂
  one_le_i := le_trans (pieceSection U h).one_le_i h1
  i_le_j := h12
  j_lt := by
    have := (pieceSection U h).j_lt
    have hce := h.run.1
    change pc.e - 1 + 1 < (Q.Γ (U.k + d)).len at this
    change l₂ + 1 < (Q.Γ (U.k + d)).len
    omega
  nobad m hm1 hm2 := (pieceSection U h).nobad m (le_trans h1 hm1) (by
    change m ≤ pc.e - 1; omega)

variable {l₁ l₂ : ℕ} (h1 : pc.c ≤ l₁) (h12 : l₁ ≤ l₂) (h2 : l₂ + 1 ≤ pc.e)

end block

end Plane

end

end Erdos910.Rudin
