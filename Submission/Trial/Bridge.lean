import Submission.Trial.Array
import Submission.BOne.Closed

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Face.Padded
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3
open scoped Classical NNReal
variable {X : Type} [MetricSpace X] [CompleteSpace X]

theorem center : BOne.CenterBound ℚ :=
  BOne.Tripod.center (BOne.Radial.cone BOne.Verified.sharp)

theorem chords {X : Type} [MetricSpace X] (h : CATZero X) : HasChords X := by
  intro x y t ht hu
  obtain ⟨γ,⟨g0,g1,gd⟩,hc⟩ := h x y
  have hI : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht,hu⟩
  refine ⟨γ t,?_,?_,fun z => ?_⟩
  · have e := gd t hI 0 ⟨le_rfl,zero_le_one⟩
    simpa only [g0,sub_zero,abs_of_nonneg ht] using e
  · have e := gd t hI 1 ⟨zero_le_one,le_rfl⟩
    rw [g1,abs_of_nonpos (sub_nonpos.mpr hu),neg_sub] at e
    exact e
  · rw [dist_comm (γ t), dist_comm x z, dist_comm y z]
    exact hc z t hI

theorem atlas_price (cat : CATZero X) (A : Prices.Atlas ℚ X) (v : Fin 3 → X)
    (hv : A.price v 2 ≤ 1) {P : ℝ} (hP : ∀ o, P ≤ wires (sites v) o) : P < rankRate := by
  obtain ⟨ha,hab,hbc,hac⟩ := sorted
  exact padded_price (sites v) (chords cat) (atlas_matrix A v hv)
    (center cat A v hv edgeC edgeB (ha.trans_le hab) hbc hac) hP

open Word3.Format
/-- Adapted from BOne.Cap.charge and Word3.Format.score (see upstream licenses).
The premise is tensor restriction, not a geometric inequality. -/
theorem score {T : Tensor ℚ (Fin 3)} (ht : Tensor.pad Unit T ≤ block)
    (f : Rectangle.Point ℚ) (hf : Monotone f) :
    Real.log (f T : ℝ) / Real.log 2 < 1000000000000 * rankRate := by
  have hp : Tensor.values 1 (NNReal.toRealHom.comp f) ∈ Tensor.ordinary ℚ (Fin 3) 1 :=
    ⟨1,⟨zero_le_one,le_rfl⟩,_,Rectangle.mono_real hf,rfl⟩
  obtain ⟨Y,_,_,v,hC,A,hA⟩ := Routing.realize_atlas (Routing.spectralComparison ℚ) hp
  have h1 : A.price v 2 ≤ 1 := by
    rw [hA]
    have h2 : f 2 = 2 := by simpa using map_natCast f 2
    simp [Tensor.values, h2, (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have hh : A.price v T / 1000000000000 < rankRate := by
    apply atlas_price (Geom.comparison_cat hC) A (rotate v) (rotate_ok A v h1)
    intro o
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 1000000000000)).mpr
    rw [mul_comm]
    change A.price (marks v o ∘ (Sum.inl : Fin 3 → Word3.Format.Sites)) T ≤ _
    rw [A.place, Function.comp_apply, Tensor.place_inl]
    exact (Diagonal.mono A _ ht).trans (bill A v o)
  rw [hA,div_lt_iff₀ (by norm_num : (0:ℝ) < 1000000000000),mul_comm] at hh
  simpa only [Tensor.values,one_mul,RingHom.comp_apply,NNReal.coe_toRealHom] using hh

/-- Tensor-side endpoint. The actual embedding of the intended coefficient
array in the five shared factors must be supplied separately. -/
theorem rank_from_score (U : Tensor ℚ (Fin 3) → Prop)
    (bound : ∀ {M : Tensor ℚ (Fin 3)}, U M → ∀ f : Rectangle.Point ℚ, Monotone f →
      Real.log (f M : ℝ) / Real.log 2 < 1000000000000 * rankRate) {I J K V : Type} [Fintype I] [Fintype J] [Fintype V]
    {T : BOne.Cap.Coeff ℚ I J K} {g : (Fin 3 → V) → ℚ}
    (e : BOne.Cap.Realizes T g) (ht : U (Tensor.array g)) :
    OAI.LinearAlgebra.SpectralBooks.asymptoticRank T ≤
      (2 : ℝ) ^ ((1000000000000 : ℝ) * rankRate) := by
  refine BOne.Cap.comparison e (Real.one_le_rpow (by norm_num)
    (by unfold rankRate; positivity)) ?_
  intro f hf
  rcases (NNReal.coe_nonneg (f (Tensor.array g))).eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  apply (Real.log_le_log_iff hp (by positivity)).mp
  rw [Real.log_rpow (by norm_num : (0:ℝ)<2)]
  exact ((div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp (bound (M := Tensor.array g) ht f hf)).le

structure Embeds (M : Tensor ℚ (Fin 3)) : Prop where
  restriction : Tensor.pad Unit M ≤ block

theorem rank_bound {I J K V : Type} [Fintype I] [Fintype J] [Fintype V]
    {T : BOne.Cap.Coeff ℚ I J K} {g : (Fin 3 → V) → ℚ}
    (e : BOne.Cap.Realizes T g) (ht : Embeds (Tensor.array g)) :
    OAI.LinearAlgebra.SpectralBooks.asymptoticRank T ≤
      (2 : ℝ) ^ ((1000000000000 : ℝ) * rankRate) := by
  exact rank_from_score Embeds (fun {M} h => score (T := M) h.restriction) e ht
end Face.Padded
