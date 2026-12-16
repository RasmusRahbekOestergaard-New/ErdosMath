import Mathlib
import Definitions.Def_E307_Basic

open Erdos307
open Finset

theorem Erdos307.num_insert_two {r : ℕ} {R : Finset ℕ} (hr : r ∉ R) :
    ((num (insert r R) : ℤ) + 2 * ∏ t ∈ insert r R, (t : ℤ) =
        r * ((num R : ℤ) + 2 * ∏ t ∈ R, (t : ℤ)) + ∏ t ∈ R, (t : ℤ)) ∧
    ((num (insert r R) : ℤ) - 2 * ∏ t ∈ insert r R, (t : ℤ) =
        r * ((num R : ℤ) - 2 * ∏ t ∈ R, (t : ℤ)) + ∏ t ∈ R, (t : ℤ)) := by sorry
