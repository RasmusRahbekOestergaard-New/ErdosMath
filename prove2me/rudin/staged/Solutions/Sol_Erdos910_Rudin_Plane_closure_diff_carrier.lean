import Mathlib
import Definitions.Def_Rudin_Continuum_Product
import Theorems.Thm_Erdos910_Rudin_Plane_frontier_carrier
import Theorems.Thm_Erdos910_Rudin_Plane_end0_eq
import Theorems.Thm_Erdos910_Rudin_Plane_end1_eq

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution (U : Section Q) : closure U.carrier \ U.carrier = U.ends := by
  ext p
  rw [frontier_carrier, RudinSeq.Section.ends, mem_union, end0_eq, end1_eq]
  constructor
  · rintro ⟨x, y, hx | hx, hy, rfl⟩
    · exact Or.inl ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    · exact Or.inr ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  · rintro (⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ | ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩)
    · exact ⟨x, y, Or.inl hx, hy, rfl⟩
    · exact ⟨x, y, Or.inr hx, hy, rfl⟩
