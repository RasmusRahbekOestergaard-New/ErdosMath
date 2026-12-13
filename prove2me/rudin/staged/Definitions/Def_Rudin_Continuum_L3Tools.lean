import Mathlib
import Definitions.Def_Rudin_Continuum_BlockSec

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section tools

variable {U : Section Q}

end tools

/-- **Property λ** for boxes: the box is in `G(S)` for a separating set `S` missing `A` such
that every section in `G(S)` meets `B`. -/
def Lam (A B : Set E) (U : Section Q) (β : Box) : Prop :=
  ∃ S, IsSeparator Q.I S ∧ Disjoint S A ∧ GB U S β ∧ ∀ W ∈ Q.G S, (W.carrier ∩ B).Nonempty

section pbox

variable {U : Section Q}

end pbox

end Plane

end

end Erdos910.Rudin
