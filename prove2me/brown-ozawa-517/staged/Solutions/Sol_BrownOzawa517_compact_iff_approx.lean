import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactification.StoneCech
import Definitions.Def_BrownOzawa_BrownOzawa517
import Theorems.Thm_BrownOzawa517_compact_iff_beta
import Theorems.Thm_BrownOzawa517_beta_iff_approx

universe u v

open BrownOzawa517
variable {G : Type u} [Group G]
variable [TopologicalSpace G] [DiscreteTopology G]
variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]
theorem solution (G : Type u) [Group G] :
    HasCompactAmenableAction G ↔ CompactRangeApprox G := by
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  exact (compact_iff_beta (G := G)).trans beta_iff_approx
