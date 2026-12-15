import Mathlib
import Definitions.Def_E528_Basic

open Finset Filter Topology
open Erdos528
variable {k : ℕ}

theorem Erdos528.IsBridge.append {i : Fin k} {m n : ℕ} {t : Fin m → Step k} {u : Fin n → Step k}
    (ht : IsBridge i t) (hu : IsBridge i u) : IsBridge i (Fin.append t u) := by sorry
