import Mathlib
import Definitions.Def_E1182_Basic

open Finset
open Erdos1182

theorem Erdos1182.F_lt_of_not_good {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hbad : ¬ IsTriangleGood G) : F n < G.edgeSet.ncard := by sorry
