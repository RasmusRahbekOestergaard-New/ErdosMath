import Mathlib
import Definitions.Def_E488_Analytic

open Finset Real
open scoped Classical
open Erdos488

theorem Erdos488.averaging (H : ∀ T Z : ℕ, 1 ≤ T → W * (67 * T - 1) * F T Z < 2 * #(Aset T))
    (Y : ℕ) :
    W * (67 - 1 / 66000) * (99 / 100) * #{u ∈ Ioc 6600000 Y | u ∈ S} ≤
      2 * 4.25 * #{u ∈ Ioc 66000 (67 * Y) | u ∈ S} := by sorry
