import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Brown and Ozawa, Theorem 2.6.8, the Følner-to-positive-definite direction
Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
For each nonempty finite F we use the normalized overlap of F and gF.
No topology on the group is needed.
-/
noncomputable section
namespace BrownOzawa268
open scoped ComplexOrder Matrix Classical
open Finset Filter Topology
variable {G : Type*} [Group G]

def tr (g : G) (F : Finset G) := F.map (Equiv.mulLeft g).toEmbedding

@[simp] lemma mem_tr (x g : G) (F : Finset G) :
    x ∈ tr g F ↔ g⁻¹ * x ∈ F := mem_map_equiv

/-- One-sided Følner condition. For equal-size sets each side contributes
half the cardinality of the symmetric difference. -/
def Folner (G : Type*) [Group G] : Prop :=
  ∀ E : Finset G, ∀ ε : ℝ, 0 < ε → ∃ F : Finset G, F.Nonempty ∧
    ∀ g ∈ E, ((F \ tr g F).card : ℝ) < ε * F.card

def PositiveDefinite (u : G → ℂ) : Prop :=
  ∀ (n : ℕ) (g : Fin n → G), (Matrix.of fun i j => u ((g i)⁻¹ * g j)).PosSemidef

def overlap (F : Finset G) (g : G) : ℂ :=
  ↑(((F ∩ tr g F).card : ℝ) / (F.card : ℝ))

theorem normalized {F : Finset G} (h : F.Nonempty) : overlap F 1 = 1 := by
  have e : tr 1 F = F := by ext; simp
  simp [overlap, e, h.card_pos.ne']

theorem finite_support (F : Finset G) : (Function.support (overlap F)).Finite := by
  apply ((F ×ˢ F).finite_toSet.image (fun z => z.1 * z.2⁻¹)).subset
  intro g hg
  have hn : (F ∩ tr g F).Nonempty := by
    by_contra ht
    exact hg (by simp [overlap, not_nonempty_iff_eq_empty.mp ht])
  obtain ⟨x, hx⟩ := hn
  obtain ⟨ha, hb⟩ := mem_inter.mp hx
  exact ⟨(x, g⁻¹ * x), mem_product.mpr ⟨ha, (mem_tr _ _ _).mp hb⟩, by simp⟩

lemma translate_card (F : Finset G) (a b : G) :
    (F ∩ tr (a⁻¹ * b) F).card = (tr a F ∩ tr b F).card := by
  rw [← card_map (s := F ∩ tr (a⁻¹ * b) F) (Equiv.mulLeft a).toEmbedding, map_inter]
  have e : tr a (tr (a⁻¹ * b) F) = tr b F := by
    ext x
    simp [mul_assoc]
  exact congrArg Finset.card (congrArg (fun t => tr a F ∩ t) e)

/-- Gram matrix of the indicators of all translates in the chosen tuple. -/
theorem positive (F : Finset G) : PositiveDefinite (overlap F) := by
  intro n g
  let S := univ.biUnion (fun i => tr (g i) F)
  let V : Matrix (↥S) (Fin n) ℂ := Matrix.of fun x i => if x.val ∈ tr (g i) F then 1 else 0
  have gram (i j : Fin n) : (Vᴴ * V) i j = ((tr (g i) F ∩ tr (g j) F).card : ℂ) := by
    let T := tr (g i) F ∩ tr (g j) F
    have sub : T ⊆ S := fun x hx => mem_biUnion.mpr
      ⟨i, mem_univ _, (mem_inter.mp hx).1⟩
    have e : S.filter (· ∈ T) = T := by rw [filter_mem_eq_inter, inter_eq_right.mpr sub]
    calc
      _ = ∑ x ∈ S, if x ∈ T then (1 : ℂ) else 0 := by
        rw [Matrix.mul_apply, sum_subtype S (p := fun x => x ∈ S) (fun _ => Iff.rfl)]
        apply sum_congr rfl
        intro x _
        by_cases hi : x.val ∈ tr (g i) F <;> by_cases hj : x.val ∈ tr (g j) F <;>
          simp only [V, Matrix.conjTranspose_apply, Matrix.of_apply, T, mem_inter, hi, hj] <;> simp
      _ = _ := by rw [sum_boole, e]
  have pos := (Matrix.posSemidef_conjTranspose_mul_self V).smul
    (show (0 : ℝ) ≤ (F.card : ℝ)⁻¹ by positivity)
  convert pos using 1
  ext i j : 1
  simp only [Matrix.of_apply, Matrix.smul_apply, gram, overlap, translate_card,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

theorem error_formula {F : Finset G} (h : F.Nonempty) (g : G) :
    dist (overlap F g) 1 = ((F \ tr g F).card : ℝ) / F.card := by
  have hp : (0 : ℝ) < F.card := by exact_mod_cast h.card_pos
  have he : ((F \ tr g F).card : ℝ) + (F ∩ tr g F).card = F.card := by
    exact_mod_cast card_sdiff_add_card_inter F (tr g F)
  have hc : 1 - ((F ∩ tr g F).card : ℝ) / F.card =
      ((F \ tr g F).card : ℝ) / F.card := by
    rw [sub_eq_iff_eq_add, ← add_div, he, div_self hp.ne']
  rw [dist_comm, dist_eq_norm, overlap, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, hc, Real.norm_of_nonneg (by positivity)]

/-- Quantitative approximation on any prescribed finite set, without countability. -/
theorem approximate (h : Folner G) (E : Finset G) {ε : ℝ} (he : 0 < ε) :
    ∃ u : G → ℂ, u 1 = 1 ∧ (Function.support u).Finite ∧ PositiveDefinite u ∧
      ∀ g ∈ E, dist (u g) 1 < ε := by
  obtain ⟨F, hn, hf⟩ := h E ε he
  refine ⟨overlap F, normalized hn, finite_support F, positive F, fun g hg => ?_⟩
  rw [error_formula hn]
  exact (div_lt_iff₀ (by exact_mod_cast hn.card_pos : (0 : ℝ) < F.card)).mpr (hf g hg)

/-- The sequence form for a countable discrete group. -/
theorem folner_to_positive_definite [Countable G] (h : Folner G) :
    ∃ u : ℕ → G → ℂ, (∀ n, u n 1 = 1 ∧ (Function.support (u n)).Finite ∧
      PositiveDefinite (u n)) ∧ ∀ g, Tendsto (fun n => u n g) atTop (𝓝 1) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat G
  choose u hu hs hp hd using fun n : ℕ =>
    approximate h ((range n).image f) (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity)
  refine ⟨u, fun n => ⟨hu n, hs n, hp n⟩, fun g => ?_⟩
  obtain ⟨k, rfl⟩ := hf g
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop k, ht.eventually (gt_mem_nhds he)] with n hn hn'
  exact (hd n (f k) (mem_image.mpr ⟨k, mem_range.mpr hn, rfl⟩)).trans hn'

/-- For an arbitrary group, direct the approximations by finite subsets
and accuracy indices, ordered coordinatewise. -/
theorem folner_to_net (h : Folner G) :
    ∃ u : (Finset G × ℕ) → G → ℂ,
      (∀ i, u i 1 = 1 ∧ (Function.support (u i)).Finite ∧ PositiveDefinite (u i)) ∧
      ∀ g, Tendsto (fun i => u i g) atTop (𝓝 1) := by
  choose u hu hs hp hd using fun i : Finset G × ℕ =>
    approximate h i.1 (show (0 : ℝ) < 1 / (i.2 + 1 : ℝ) by positivity)
  refine ⟨u, fun i => ⟨hu i, hs i, hp i⟩, fun g => ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds he))
  refine eventually_atTop.2 ⟨({g}, k), fun i hi => ?_⟩
  have sub : ({g} : Finset G) ⊆ i.1 := hi.1
  exact (hd i g (sub (mem_singleton_self _))).trans (hk i.2 hi.2)

end BrownOzawa268

#print axioms BrownOzawa268.positive
#print axioms BrownOzawa268.approximate
#print axioms BrownOzawa268.folner_to_positive_definite
#print axioms BrownOzawa268.folner_to_net
