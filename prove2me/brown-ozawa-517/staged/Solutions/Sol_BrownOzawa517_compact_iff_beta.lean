import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactification.StoneCech
import Definitions.Def_BrownOzawa_BrownOzawa517
import Theorems.Thm_BrownOzawa517_amenable_beta_of_compact

universe u v

section
noncomputable section
namespace BrownOzawa517
variable {G : Type u} [Group G]

variable [TopologicalSpace G] [DiscreteTopology G]

scoped instance betaContinuous : ContinuousConstSMul G (StoneCech G) :=
  ⟨continuous_left⟩

variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]

end BrownOzawa517
end

end

open BrownOzawa517
variable {G : Type u} [Group G]
variable [TopologicalSpace G] [DiscreteTopology G]
variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]
theorem solution :
    HasCompactAmenableAction G ↔ AmenableAction G (StoneCech G) := by
  constructor
  · rintro ⟨Y, t, c, h, ⟨y⟩, a, b, ha⟩
    exact amenable_beta_of_compact y ha
  · intro h
    exact ⟨StoneCech G, inferInstance, inferInstance, inferInstance,
      ⟨stoneCechUnit 1⟩, betaAction, betaContinuous, h⟩
