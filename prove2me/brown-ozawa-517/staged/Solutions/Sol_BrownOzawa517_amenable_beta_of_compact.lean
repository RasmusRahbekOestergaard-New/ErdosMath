import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactification.StoneCech
import Definitions.Def_BrownOzawa_BrownOzawa517
import Theorems.Thm_BrownOzawa517_pullback
import Theorems.Thm_BrownOzawa517_orbit_extension

universe u v

open BrownOzawa517
variable {G : Type u} [Group G]
variable [TopologicalSpace G] [DiscreteTopology G]
variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]
include G in
theorem solution (x : X) (h : AmenableAction G X) :
    AmenableAction G (StoneCech G) := by
  obtain ⟨f, ⟨hf, _, he⟩, _⟩ := orbit_extension (G := G) x
  exact pullback f hf he h
