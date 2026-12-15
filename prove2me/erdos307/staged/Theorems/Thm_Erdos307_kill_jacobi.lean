import Mathlib
import Definitions.Def_E307_Basic

open Erdos307
open Finset

theorem Erdos307.kill_jacobi {d : ℕ} {α M' : ℤ} (hdvd : (d : ℤ) ∣ α) (hJ : jacobiSym M' d = -1)
    (r : ℤ) : ¬ IsSquare (r * α + M') := by sorry
