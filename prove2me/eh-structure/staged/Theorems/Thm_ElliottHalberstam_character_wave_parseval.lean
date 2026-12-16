import Mathlib
import Definitions.Def_EH_ResidueMeanSquare

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.character_wave_parseval {q : ℕ} [NeZero q] (S : Finset (DirichletCharacter ℂ q))
    (c : DirichletCharacter ℂ q → ℂ) :
    ∑ a : (ZMod q)ˣ, ‖∑ χ ∈ S, (starRingEnd ℂ) (χ a) * c χ‖ ^ 2 =
      q.totient * ∑ χ ∈ S, ‖c χ‖ ^ 2 := by sorry
