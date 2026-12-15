import Mathlib
import Definitions.Def_E881_Basic

open Filter
open Erdos881

theorem Erdos881.IsAsymptoticAddBasisOfOrder.mono {A A' : Set ℕ} {k : ℕ} (h : A ⊆ A')
    (hA : IsAsymptoticAddBasisOfOrder A k) : IsAsymptoticAddBasisOfOrder A' k := by sorry
