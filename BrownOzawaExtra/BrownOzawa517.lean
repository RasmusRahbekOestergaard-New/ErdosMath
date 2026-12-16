import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Brown–Ozawa 5.1.7 — the two amenable-action conditions
Tested with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Run with lake env lean -DwarningAsError=true BrownOzawa517.lean.

For discrete groups continuity of each translation is sufficient.
We use norm-continuous probability maps with uniform error on each finite
test set. The C*-exactness clauses are outside the scope of this file.
-/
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

theorem translate_isometry (s : G) : Isometry (translate s) := by
  apply Isometry.of_dist_eq
  intro p q
  change dist (translate s p).val (translate s q).val = dist p.val q.val
  have hp : 0 < (1 : ENNReal).toReal := by simp
  rw [dist_eq_norm, dist_eq_norm, lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp (p.val-q.val)]
  exact congrArg (fun r : ℝ => r ^ (1 / (1 : ENNReal).toReal))
    ((Equiv.mulLeft s⁻¹).tsum_eq (fun t => ‖(p.val - q.val) t‖ ^ (1 : ENNReal).toReal))

/-- Uniform approximate equivariance for continuous probability maps. -/
def AmenableAction (G : Type u) [Group G] (X : Type v) [TopologicalSpace X] [MulAction G X] :=
  ∀ F : Finset G, ∀ ε : ℝ, 0 < ε → ∃ m : X → Prob G, Continuous m ∧
    ∀ s ∈ F, ∀ x, dist (m (s • x)) (translate s (m x)) < ε

theorem pullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] (f : X → Y) (hf : Continuous f)
    (he : ∀ s : G, ∀ x, f (s • x) = s • f x) (h : AmenableAction G Y) :
    AmenableAction G X := by
  intro F ε hε
  obtain ⟨m, hm, ha⟩ := h F ε hε
  refine ⟨m ∘ f, hm.comp hf, fun s hs x => ?_⟩
  simpa only [Function.comp_apply, he] using ha s hs (f x)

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

scoped instance betaContinuous : ContinuousConstSMul G (StoneCech G) :=
  ⟨continuous_left⟩

variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- Every orbit extends uniquely to a continuous equivariant map from βG. -/
theorem orbit_extension (x : X) :
    ∃! f : StoneCech G → X, Continuous f ∧ (∀ t, f (stoneCechUnit t) = t • x) ∧
      ∀ s : G, ∀ p, f (s • p) = s • f p := by
  have hc : Continuous (fun t : G => t • x) := continuous_of_discreteTopology
  let f := stoneCechExtend hc
  have hf : Continuous f := continuous_stoneCechExtend hc
  have hu (t : G) : f (stoneCechUnit t) = t • x := stoneCechExtend_stoneCechUnit hc t
  refine ⟨f, ⟨hf, hu, fun s => ?_⟩, ?_⟩
  · have eq : f ∘ left s = (fun y => s • y) ∘ f := stoneCech_hom_ext
      (hf.comp (continuous_left s)) ((continuous_const_smul s).comp hf)
      (by funext t; simp only [Function.comp_apply, left_unit, hu, mul_smul])
    exact fun p => congrFun eq p
  · intro g hg
    exact stoneCech_hom_ext hg.1 hf (funext fun t => (hg.2.1 t).trans (hu t).symm)

include G in
theorem amenable_beta_of_compact (x : X) (h : AmenableAction G X) :
    AmenableAction G (StoneCech G) := by
  obtain ⟨f, ⟨hf, _, he⟩, _⟩ := orbit_extension (G := G) x
  exact pullback f hf he h

def HasCompactAmenableAction (G : Type u) [Group G] : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
    (_ : Nonempty Y) (_ : MulAction G Y) (_ : ContinuousConstSMul G Y), AmenableAction G Y

theorem compact_iff_beta :
    HasCompactAmenableAction G ↔ AmenableAction G (StoneCech G) := by
  constructor
  · rintro ⟨Y, t, c, h, ⟨y⟩, a, b, ha⟩
    exact amenable_beta_of_compact y ha
  · intro h
    exact ⟨StoneCech G, inferInstance, inferInstance, inferInstance,
      ⟨stoneCechUnit 1⟩, betaAction, betaContinuous, h⟩

/-- A criterion on G itself. Each approximating map has image inside
a compact subset of ℓ¹-probabilities, which can vary with F and ε. -/
def CompactRangeApprox (G : Type u) [Group G] : Prop :=
  ∀ F : Finset G, ∀ ε : ℝ, 0 < ε →
    ∃ (m : G → Prob G) (K : Set (Prob G)), IsCompact K ∧ (∀ t, m t ∈ K) ∧
      ∀ s ∈ F, ∀ t, dist (m (s*t)) (translate s (m t)) < ε

theorem beta_iff_approx :
    AmenableAction G (StoneCech G) ↔ CompactRangeApprox G := by
  constructor
  · intro h F ε hε
    obtain ⟨m, hm, ha⟩ := h F ε hε
    refine ⟨m ∘ stoneCechUnit, Set.range m, isCompact_range hm,
      fun t => Set.mem_range_self _, fun s hs t => ?_⟩
    change dist (m (stoneCechUnit (s*t))) (translate s (m (stoneCechUnit t))) < ε
    rw [← left_unit]
    exact ha s hs (stoneCechUnit t)
  · intro h F ε hε
    obtain ⟨m, K, hk, hm, ha⟩ := h F (ε/2) (half_pos hε)
    let : CompactSpace K := isCompact_iff_compactSpace.mp hk
    have hc : Continuous (fun t => (⟨m t, hm t⟩ : K)) := continuous_of_discreteTopology
    let f : StoneCech G → Prob G := fun p => (stoneCechExtend hc p).val
    have hf : Continuous f := continuous_subtype_val.comp (continuous_stoneCechExtend hc)
    have hu (t : G) : f (stoneCechUnit t) = m t := by simp [f]
    refine ⟨f, hf, fun s hs p => ?_⟩
    -- The closed bound ε/2 survives extension from the dense image of G.
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    change dist (f (left s p)) (translate s (f p)) ≤ ε / 2
    refine denseRange_stoneCechUnit.induction_on p
      (isClosed_le ((hf.comp (continuous_left s)).dist
        ((translate_isometry s).continuous.comp hf)) continuous_const) ?_
    intro t
    rw [left_unit, hu, hu]
    exact (ha s hs t).le

/-- Equivalent criterion with no compactification in the statement. -/
theorem compact_iff_approx (G : Type u) [Group G] :
    HasCompactAmenableAction G ↔ CompactRangeApprox G := by
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  exact (compact_iff_beta (G := G)).trans beta_iff_approx

end BrownOzawa517
end

#print axioms BrownOzawa517.orbit_extension
#print axioms BrownOzawa517.compact_iff_beta
#print axioms BrownOzawa517.beta_iff_approx
#print axioms BrownOzawa517.compact_iff_approx
