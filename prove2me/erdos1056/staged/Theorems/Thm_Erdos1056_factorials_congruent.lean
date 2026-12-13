import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.Def_Erdos1056

open Finset Nat

theorem Erdos1056.factorials_congruent : ∀ m ∈ ([45566, 291444, 1119644, 3438999, 3614660, 4448849, 5767103, 11242336, 11684541, 12800791, 18784810, 19897411, 19969551, 23762668, 33505794, 34394461] : List ℕ), m ! % 34614961 = 33919633 := by sorry
