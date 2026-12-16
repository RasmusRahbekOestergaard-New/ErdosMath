import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactification.StoneCech
import Definitions.Def_BrownOzawa_BrownOzawa517

universe u v

open BrownOzawa517
variable {G : Type u} [Group G]
variable [TopologicalSpace G] [DiscreteTopology G]
variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]

theorem BrownOzawa517.orbit_extension (x : X) :
    ∃! f : StoneCech G → X, Continuous f ∧ (∀ t, f (stoneCechUnit t) = t • x) ∧
      ∀ s : G, ∀ p, f (s • p) = s • f p := by sorry
