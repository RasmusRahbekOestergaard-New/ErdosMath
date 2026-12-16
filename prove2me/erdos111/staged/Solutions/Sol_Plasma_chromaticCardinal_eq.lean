import Mathlib
import Definitions.Def_E111_Bridge

universe u 

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Plasma
theorem solution {V : Type u} (G : SimpleGraph V) :
    chromaticCardinal G = FC.chromaticCardinal G := by
  unfold chromaticCardinal FC.chromaticCardinal
  congr 1
  ext κ
  constructor
  · rintro ⟨α, hα, hc⟩
    exact ⟨α, hα, hc⟩
  · rintro ⟨α, hα, hc⟩
    exact ⟨α, hα, hc⟩
