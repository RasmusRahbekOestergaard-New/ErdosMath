import Mathlib
import Definitions.Def_E128_Grotzsch

section
namespace Erdos128.Slab

open Finset

theorem grotzsch_no_triangle : ∀ a b c : Fin 11,
    grotzsch.Adj a b → grotzsch.Adj a c → grotzsch.Adj b c → False := by decide

end Erdos128.Slab
end

open Erdos128
open Erdos128.Slab
open Finset
theorem solution : grotzsch.CliqueFree 3 := by
  intro t ht
  rw [SimpleGraph.is3Clique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := ht
  exact grotzsch_no_triangle a b c hab hac hbc
