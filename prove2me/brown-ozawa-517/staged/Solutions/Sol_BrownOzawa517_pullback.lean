import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactification.StoneCech
import Definitions.Def_BrownOzawa_BrownOzawa517

universe u v

open BrownOzawa517
variable {G : Type u} [Group G]
theorem solution {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] (f : X → Y) (hf : Continuous f)
    (he : ∀ s : G, ∀ x, f (s • x) = s • f x) (h : AmenableAction G Y) :
    AmenableAction G X := by
  intro F ε hε
  obtain ⟨m, hm, ha⟩ := h F ε hε
  refine ⟨m ∘ f, hm.comp hf, fun s hs x => ?_⟩
  simpa only [Function.comp_apply, he] using ha s hs (f x)
