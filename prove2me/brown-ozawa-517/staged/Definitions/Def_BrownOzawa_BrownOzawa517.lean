import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactification.StoneCech

noncomputable section
namespace BrownOzawa517
universe u v
variable {G : Type u} [Group G]

abbrev L1 (G : Type u) := ↥(lp (fun _ : G => ℝ) 1)

/-- Probability measures on a discrete group with the ℓ¹ metric. -/
def Prob (G : Type u) := {p : L1 G // (∀ t, 0 ≤ p t) ∧ HasSum (fun t => p t) 1}

instance : MetricSpace (Prob G) := inferInstanceAs
  (MetricSpace {p : L1 G // (∀ t, 0 ≤ p t) ∧ HasSum (fun t => p t) 1})

def translate (s : G) (p : Prob G) : Prob G := by
  let e := Equiv.mulLeft s⁻¹
  have hp : 0 < (1 : ENNReal).toReal := by simp
  refine ⟨⟨fun t => p.val (e t), (memℓp_gen_iff hp).mpr
    (e.summable_iff.mpr ((memℓp_gen_iff hp).mp (lp.memℓp p.val)))⟩,
    fun t => p.property.1 (e t), e.hasSum_iff.mpr p.property.2⟩

/-- Uniform approximate equivariance for continuous probability maps. -/
def AmenableAction (G : Type u) [Group G] (X : Type v) [TopologicalSpace X] [MulAction G X] :=
  ∀ F : Finset G, ∀ ε : ℝ, 0 < ε → ∃ m : X → Prob G, Continuous m ∧
    ∀ s ∈ F, ∀ x, dist (m (s • x)) (translate s (m x)) < ε

variable [TopologicalSpace G] [DiscreteTopology G]

def left (s : G) : StoneCech G → StoneCech G :=
  stoneCechExtend (continuous_of_discreteTopology
    (f := fun t : G => stoneCechUnit (s * t)))

@[simp] theorem left_unit (s t : G) : left s (stoneCechUnit t) = stoneCechUnit (s*t) :=
  stoneCechExtend_stoneCechUnit _ t

theorem continuous_left (s : G) : Continuous (left s) := continuous_stoneCechExtend _

scoped instance betaAction : MulAction G (StoneCech G) where
  smul := left
  one_smul := by
    have e : left (1 : G) = id := stoneCech_hom_ext (continuous_left _) continuous_id
      (by funext t; simp)
    exact fun x => congrFun e x
  mul_smul s t := by
    have e : left (s*t) = left s ∘ left t := stoneCech_hom_ext (continuous_left _)
      ((continuous_left s).comp (continuous_left t)) (by funext x; simp [mul_assoc])
    exact fun x => congrFun e x

variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]

def HasCompactAmenableAction (G : Type u) [Group G] : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
    (_ : Nonempty Y) (_ : MulAction G Y) (_ : ContinuousConstSMul G Y), AmenableAction G Y

/-- A criterion on G itself. Each approximating map has image inside
a compact subset of ℓ¹-probabilities, which can vary with F and ε. -/
def CompactRangeApprox (G : Type u) [Group G] : Prop :=
  ∀ F : Finset G, ∀ ε : ℝ, 0 < ε →
    ∃ (m : G → Prob G) (K : Set (Prob G)), IsCompact K ∧ (∀ t, m t ∈ K) ∧
      ∀ s ∈ F, ∀ t, dist (m (s*t)) (translate s (m t)) < ε

end BrownOzawa517
end

