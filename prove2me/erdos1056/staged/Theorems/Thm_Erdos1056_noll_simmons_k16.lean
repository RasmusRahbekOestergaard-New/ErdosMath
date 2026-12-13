import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.Def_Erdos1056

open Finset
open Nat

theorem Erdos1056.noll_simmons_k16 :
    ∃ (p : ℕ) (_ : p.Prime) (Q : Fin 16 → ℕ) (_ : StrictMono Q) (_ : ∀ i, Q i < p),
      ∀ i j : Fin 16, (Q i)! ≡ (Q j)! [MOD p] := by sorry
