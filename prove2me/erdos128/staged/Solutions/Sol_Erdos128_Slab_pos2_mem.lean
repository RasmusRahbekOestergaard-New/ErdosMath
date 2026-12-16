import Mathlib
import Definitions.Def_E128_StrongSlab

section
namespace Erdos128.Slab

open Finset

noncomputable section

instance (S : Finset (Fin 5)) : Decidable (Indep S) := by unfold Indep; infer_instance

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable (c : Fin 5 → V)

variable {G c}

end

end Erdos128.Slab
end

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
theorem solution : ∀ S : Finset (Fin 5), Indep S → ∀ i s, pos2 S i s ∈ cand S := by decide
