import Mathlib
import Definitions.Def_E128_Blowup
import Theorems.Thm_Erdos128_not_denseOnHalves_of_hom_cycleGraph

open Erdos128
open SimpleGraph Finset
theorem solution {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Colorable 2) : ¬ DenseOnHalves G := by
  obtain ⟨c⟩ := hG
  let φ : (⊤ : SimpleGraph (Fin 2)) →g cycleGraph 5 :=
    ⟨fun x => Fin.castLE (by norm_num) x, by decide⟩
  exact not_denseOnHalves_of_hom_cycleGraph (φ.comp c)
