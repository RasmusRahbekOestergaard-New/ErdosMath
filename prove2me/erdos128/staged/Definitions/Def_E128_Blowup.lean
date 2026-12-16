import Mathlib
import Definitions.Def_E128_Basic

namespace Erdos128

open SimpleGraph Finset

/-- Size of the `k`-th class of a homomorphism to `C₅`. -/
noncomputable def classCard {V : Type*} {G : SimpleGraph V}
    (f : G →g cycleGraph 5) (k : Fin 5) : ℕ :=
  Nat.card {v // f v = k}

end Erdos128
