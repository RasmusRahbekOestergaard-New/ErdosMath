import BrownOzawa.BlockOperator
import BrownOzawa.OperatorSystem
import BrownOzawa.Nuclear
import BrownOzawa.Stinespring

/-!
# Arveson's extension theorem (Brown–Ozawa, Theorem 1.6.1)

Let `E ⊆ A` be an operator system in a unital C⋆-algebra and `φ : E → 𝔹(H)` a contractive
completely positive map. Then `φ` extends to a contractive completely positive map `A → 𝔹(H)`
(`BrownOzawa.arveson_extension`).

The proof is the one in the book. For a finite set `S ⊆ H`, let `b` be an orthonormal basis of
`W = span S` and compress `φ` to `φ_S : E → Mₖ(ℂ)`, `φ_S(x)_ij = ⟪bᵢ, φ(x) bⱼ⟫`. This is completely
positive, so it extends to `A` by Corollary 1.5.16 (`IsOperatorSystem.exists_cp_extension`).
Putting the extension back on `H` through `T ↦ ∑ᵢⱼ Tᵢⱼ |bᵢ⟩⟨bⱼ|` gives a contractive completely
positive map `Φ_S : A → 𝔹(H)` which agrees with `φ` on `E` when compressed to `W`. A limit of the
`Φ_S` along an ultrafilter finer than the filter of finite sets converges in the weak operator
topology. We take this limit entrywise, on the scalars `⟪ξ, Φ_S(a) η⟫`, and rebuild the operator by
the Riesz representation theorem; positivity of the amplifications is read off from quadratic forms
through `BrownOzawa.cstarMatrix_clm_nonneg_iff`.
-/

open scoped ComplexOrder InnerProductSpace Topology CStarAlgebra
open ContinuousLinearMap Filter

noncomputable section

namespace BrownOzawa

namespace Arveson

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Matrices acting through a finite family of vectors -/

/-- The map `T ↦ ∑ᵢⱼ Tᵢⱼ |bᵢ⟩⟨bⱼ|` from `Mₖ(ℂ)` to `𝔹(H)`. -/
def matOp {k : ℕ} (b : Fin k → H) : CStarMatrix (Fin k) (Fin k) ℂ →ₗ[ℂ] (H →L[ℂ] H) where
  toFun T := ∑ i, ∑ j, T i j • (innerSL ℂ (b j)).smulRight (b i)
  map_add' S T := by
    simp only [CStarMatrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c T := by
    simp only [CStarMatrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

omit [CompleteSpace H] in
lemma inner_matOp {k : ℕ} (b : Fin k → H) (T : CStarMatrix (Fin k) (Fin k) ℂ) (ξ η : H) :
    ⟪ξ, matOp b T η⟫_ℂ = ∑ i, ∑ j, T i j * (⟪ξ, b i⟫_ℂ * ⟪b j, η⟫_ℂ) := by
  simp only [matOp, LinearMap.coe_mk, AddHom.coe_mk, sum_apply, inner_sum, smul_apply,
    smulRight_apply, innerSL_apply_apply, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [CompleteSpace H] in
/-- Expanding `⟪∑ uᵢ bᵢ, T (∑ wⱼ bⱼ)⟫`. -/
lemma inner_comb {k : ℕ} (b : Fin k → H) (T : H →L[ℂ] H) (u w : Fin k → ℂ) :
    ⟪∑ i, u i • b i, T (∑ j, w j • b j)⟫_ℂ = ∑ i, ∑ j, star (u i) * ⟪b i, T (b j)⟫_ℂ * w j := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.star_def]
  ring

/-- `T ↦ ∑ᵢⱼ Tᵢⱼ |bᵢ⟩⟨bⱼ|` is completely positive. -/
def cpMatOp {k : ℕ} (b : Fin k → H) : CStarMatrix (Fin k) (Fin k) ℂ →CP (H →L[ℂ] H) where
  toLinearMap := matOp b
  map_cstarMatrix_nonneg' n M hM := by
    refine (cstarMatrix_clm_nonneg_iff _).mpr fun ξ => ?_
    have h := (cstarMatrix_nonneg_iff M).mp hM fun p i => ⟪b i, ξ p⟫_ℂ
    convert h using 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    change ⟪ξ p, matOp b (M p q) (ξ q)⟫_ℂ = _
    rw [inner_matOp]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, inner_conj_symm]
    ring

@[simp] lemma cpMatOp_apply {k : ℕ} (b : Fin k → H) (T : CStarMatrix (Fin k) (Fin k) ℂ) :
    cpMatOp b T = matOp b T := rfl

omit [CompleteSpace H] in
/-- An operator whose matrix coefficients are bounded by `C ‖ξ‖ ‖η‖` has norm at most `C`. -/
lemma opNorm_le_of_inner {T : H →L[ℂ] H} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ξ η, ‖⟪ξ, T η⟫_ℂ‖ ≤ C * ‖ξ‖ * ‖η‖) : ‖T‖ ≤ C := by
  refine opNorm_le_bound _ hC fun η => ?_
  have h1 : ‖T η‖ ^ 2 ≤ C * ‖T η‖ * ‖η‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact (RCLike.re_le_norm _).trans (h (T η) η)
  rcases (norm_nonneg (T η)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

/-! ### Compression to the span of a finite set -/

section Compression

variable (S : Finset H)

/-- The span of a finite set of vectors. -/
abbrev W : Submodule ℂ H := Submodule.span ℂ (S : Set H)

/-- Its dimension. -/
abbrev dim : ℕ := Module.finrank ℂ (W S)

/-- An orthonormal basis of `W S`, as vectors of `H`. -/
def bas (i : Fin (dim S)) : H := (stdOrthonormalBasis ℂ (W S) i : H)

omit [CompleteSpace H] in
lemma inner_bas (i j : Fin (dim S)) : ⟪bas S i, bas S j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ (W S)).orthonormal i j

/-- The orthogonal projection onto `W S`, written in the basis. -/
def proj (ξ : H) : H := ∑ i, ⟪bas S i, ξ⟫_ℂ • bas S i

omit [CompleteSpace H] in
lemma proj_of_mem {ξ : H} (hξ : ξ ∈ W S) : proj S ξ = ξ := by
  have h := (stdOrthonormalBasis ℂ (W S)).sum_repr' ⟨ξ, hξ⟩
  have h2 := congrArg Subtype.val h
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
  exact h2

omit [CompleteSpace H] in
lemma inner_bas_proj (i : Fin (dim S)) (ξ : H) : ⟪bas S i, proj S ξ⟫_ℂ = ⟪bas S i, ξ⟫_ℂ := by
  simp only [proj, inner_sum, inner_smul_right, inner_bas, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [CompleteSpace H] in
lemma inner_proj_left (ξ y : H) :
    ⟪proj S ξ, y⟫_ℂ = ∑ i, starRingEnd ℂ ⟪bas S i, ξ⟫_ℂ * ⟪bas S i, y⟫_ℂ := by
  simp only [proj, sum_inner, inner_smul_left]

omit [CompleteSpace H] in
lemma norm_proj_le (ξ : H) : ‖proj S ξ‖ ≤ ‖ξ‖ := by
  have h1 : ⟪proj S ξ, proj S ξ⟫_ℂ = ⟪proj S ξ, ξ⟫_ℂ := by
    rw [inner_proj_left, inner_proj_left]
    simp only [inner_bas_proj]
  have h2 : ‖proj S ξ‖ ^ 2 ≤ ‖proj S ξ‖ * ‖ξ‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h1]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases (norm_nonneg (proj S ξ)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

omit [CompleteSpace H] in
lemma inner_matOp_eq (T : H →L[ℂ] H) (ξ η : H) :
    ⟪ξ, matOp (bas S) (CStarMatrix.ofMatrix fun i j => ⟪bas S i, T (bas S j)⟫_ℂ) η⟫_ℂ =
      ⟪proj S ξ, T (proj S η)⟫_ℂ := by
  rw [inner_matOp, proj, proj, inner_comb]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, inner_conj_symm]
  change ⟪bas S i, T (bas S j)⟫_ℂ * _ = _
  ring

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {E : Submodule ℂ A}

/-- `φ` compressed to `W S`: `φ_S(x)ᵢⱼ = ⟪bᵢ, φ(x) bⱼ⟫`. -/
def compress (φ : E →ₗ[ℂ] (H →L[ℂ] H)) : E →ₗ[ℂ] CStarMatrix (Fin (dim S)) (Fin (dim S)) ℂ where
  toFun x := CStarMatrix.ofMatrix fun i j => ⟪bas S i, φ x (bas S j)⟫_ℂ
  map_add' x y := by
    ext i j
    change ⟪bas S i, φ (x + y) (bas S j)⟫_ℂ =
      ⟪bas S i, φ x (bas S j)⟫_ℂ + ⟪bas S i, φ y (bas S j)⟫_ℂ
    rw [map_add, add_apply, inner_add_right]
  map_smul' c x := by
    ext i j
    change ⟪bas S i, φ (c • x) (bas S j)⟫_ℂ = c * ⟪bas S i, φ x (bas S j)⟫_ℂ
    rw [map_smul, smul_apply, inner_smul_right]

end Compression

end Arveson

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {E : Submodule ℂ A}

/-- A linear map `φ : E → 𝔹(H)` on an operator system is *completely positive* if each
amplification `φₙ : Mₙ(E) → Mₙ(𝔹(H))` sends positive matrices (positive in `Mₙ(A)`) to positive
matrices. -/
def IsCompletelyPositiveOnB (φ : E →ₗ[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ (n : ℕ) (X : CStarMatrix (Fin n) (Fin n) A) (hX : ∀ i j, X i j ∈ E), 0 ≤ X →
    0 ≤ (CStarMatrix.ofMatrix fun i j => φ ⟨X i j, hX i j⟩ :
      CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H))

namespace Arveson

variable {φ : E →ₗ[ℂ] (H →L[ℂ] H)}

lemma compress_cp (S : Finset H) (hφ : IsCompletelyPositiveOnB φ) :
    IsOperatorSystem.IsCompletelyPositiveOn (compress S φ) := by
  intro n X hX hX0
  refine (cstarMatrix_nonneg_iff _).mpr fun v => ?_
  have h := sum_inner_nonneg_of_nonneg _ (hφ n X hX hX0) fun p => ∑ i, v p i • bas S i
  convert h using 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [inner_comb]
  rfl

variable (hE : IsOperatorSystem E) (hφ : IsCompletelyPositiveOnB φ)

/-- A completely positive extension of `φ_S` to `A`. -/
def ext (S : Finset H) : A →CP CStarMatrix (Fin (dim S)) (Fin (dim S)) ℂ :=
  (hE.exists_cp_extension (compress S φ) (compress_cp S hφ)).choose

lemma ext_spec (S : Finset H) (x : E) : ext hE hφ S x = compress S φ x :=
  (hE.exists_cp_extension (compress S φ) (compress_cp S hφ)).choose_spec x

/-- `Φ_S : A → 𝔹(H)`, the extension of `φ_S` put back on `H`. -/
def big (S : Finset H) : A →CP (H →L[ℂ] H) := cpComp (cpMatOp (bas S)) (ext hE hφ S)

lemma inner_big_mem (S : Finset H) (x : E) (ξ η : H) :
    ⟪ξ, big hE hφ S x η⟫_ℂ = ⟪proj S ξ, φ x (proj S η)⟫_ℂ := by
  rw [big, cpComp_apply, cpMatOp_apply, ext_spec]
  exact inner_matOp_eq S (φ x) ξ η

lemma norm_big_le (hφ1 : ‖φ hE.one‖ ≤ 1) (S : Finset H) (a : A) : ‖big hE hφ S a‖ ≤ ‖a‖ := by
  have h1 : ‖big hE hφ S 1‖ ≤ 1 := by
    refine opNorm_le_of_inner zero_le_one fun ξ η => ?_
    rw [← hE.coe_one, inner_big_mem]
    calc ‖⟪proj S ξ, φ hE.one (proj S η)⟫_ℂ‖ ≤ ‖proj S ξ‖ * (‖φ hE.one‖ * ‖proj S η‖) :=
          (norm_inner_le_norm _ _).trans (by gcongr; exact le_opNorm _ _)
      _ ≤ ‖ξ‖ * (1 * ‖η‖) := by
          gcongr
          · exact norm_proj_le S ξ
          · exact norm_proj_le S η
      _ = 1 * ‖ξ‖ * ‖η‖ := by ring
  calc ‖big hE hφ S a‖ ≤ ‖big hE hφ S 1‖ * ‖a‖ := norm_map_le _ a
    _ ≤ 1 * ‖a‖ := by gcongr
    _ = ‖a‖ := one_mul _

/-! ### The ultralimit -/

/-- An ultrafilter on finite subsets of `H` finer than `atTop`. -/
def ufil : Ultrafilter (Finset H) := Ultrafilter.of atTop

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma eventually_mem (ξ : H) : ∀ᶠ S in ((ufil : Ultrafilter (Finset H)) : Filter (Finset H)), ξ ∈ S :=
  Ultrafilter.of_le (atTop : Filter (Finset H)) <|
    (eventually_ge_atTop {ξ}).mono fun _ h => h (Finset.mem_singleton_self ξ)

/-- A bounded complex sequence converges along an ultrafilter. -/
lemma tendsto_limUnder {ι : Type*} (U : Ultrafilter ι) (f : ι → ℂ) {C : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ C) : Tendsto f U (𝓝 (limUnder (U : Filter ι) f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds (U.map f)
    (by
      rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
      exact Filter.univ_mem' fun i => by simpa using hf i)
  exact tendsto_nhds_limUnder ⟨x, hx⟩

/-- `L(a, ξ, η) = lim_S ⟪ξ, Φ_S(a) η⟫`. -/
def lim (a : A) (ξ η : H) : ℂ :=
  limUnder ((ufil : Ultrafilter (Finset H)) : Filter (Finset H)) fun S => ⟪ξ, big hE hφ S a η⟫_ℂ

variable (hφ1 : ‖φ hE.one‖ ≤ 1)

include hφ1 in
lemma bound (S : Finset H) (a : A) (ξ η : H) :
    ‖⟪ξ, big hE hφ S a η⟫_ℂ‖ ≤ ‖a‖ * ‖ξ‖ * ‖η‖ :=
  calc ‖⟪ξ, big hE hφ S a η⟫_ℂ‖ ≤ ‖ξ‖ * (‖big hE hφ S a‖ * ‖η‖) :=
        (norm_inner_le_norm _ _).trans (by gcongr; exact le_opNorm _ _)
    _ ≤ ‖ξ‖ * (‖a‖ * ‖η‖) := by gcongr; exact norm_big_le hE hφ hφ1 S a
    _ = ‖a‖ * ‖ξ‖ * ‖η‖ := by ring

include hφ1 in
lemma tendsto_lim (a : A) (ξ η : H) :
    Tendsto (fun S => ⟪ξ, big hE hφ S a η⟫_ℂ) (ufil : Ultrafilter (Finset H))
      (𝓝 (lim hE hφ a ξ η)) :=
  tendsto_limUnder _ _ (bound hE hφ hφ1 · a ξ η)

include hφ1 in
lemma lim_add (a a' : A) (ξ η : H) :
    lim hE hφ (a + a') ξ η = lim hE hφ a ξ η + lim hE hφ a' ξ η := by
  refine tendsto_nhds_unique (tendsto_lim hE hφ hφ1 _ ξ η) ?_
  have := (tendsto_lim hE hφ hφ1 a ξ η).add (tendsto_lim hE hφ hφ1 a' ξ η)
  simpa only [map_add, add_apply, inner_add_right] using this

include hφ1 in
lemma lim_smul (c : ℂ) (a : A) (ξ η : H) : lim hE hφ (c • a) ξ η = c * lim hE hφ a ξ η := by
  refine tendsto_nhds_unique (tendsto_lim hE hφ hφ1 _ ξ η) ?_
  have := (tendsto_lim hE hφ hφ1 a ξ η).const_mul c
  simpa only [map_smul, smul_apply, inner_smul_right] using this

include hφ1 in
lemma lim_add_right (a : A) (ξ η η' : H) :
    lim hE hφ a ξ (η + η') = lim hE hφ a ξ η + lim hE hφ a ξ η' := by
  refine tendsto_nhds_unique (tendsto_lim hE hφ hφ1 _ ξ _) ?_
  have := (tendsto_lim hE hφ hφ1 a ξ η).add (tendsto_lim hE hφ hφ1 a ξ η')
  simpa only [map_add, inner_add_right] using this

include hφ1 in
lemma lim_smul_right (a : A) (c : ℂ) (ξ η : H) :
    lim hE hφ a ξ (c • η) = c * lim hE hφ a ξ η := by
  refine tendsto_nhds_unique (tendsto_lim hE hφ hφ1 _ ξ _) ?_
  have := (tendsto_lim hE hφ hφ1 a ξ η).const_mul c
  simpa only [map_smul, inner_smul_right] using this

include hφ1 in
lemma lim_add_left (a : A) (ξ ξ' η : H) :
    lim hE hφ a (ξ + ξ') η = lim hE hφ a ξ η + lim hE hφ a ξ' η := by
  refine tendsto_nhds_unique (tendsto_lim hE hφ hφ1 _ _ η) ?_
  have := (tendsto_lim hE hφ hφ1 a ξ η).add (tendsto_lim hE hφ hφ1 a ξ' η)
  simpa only [inner_add_left] using this

include hφ1 in
lemma lim_smul_left (a : A) (c : ℂ) (ξ η : H) :
    lim hE hφ a (c • ξ) η = starRingEnd ℂ c * lim hE hφ a ξ η := by
  refine tendsto_nhds_unique (tendsto_lim hE hφ hφ1 _ _ η) ?_
  have := (tendsto_lim hE hφ hφ1 a ξ η).const_mul (starRingEnd ℂ c)
  simpa only [inner_smul_left] using this

include hφ1 in
lemma norm_lim_le (a : A) (ξ η : H) : ‖lim hE hφ a ξ η‖ ≤ ‖a‖ * ‖ξ‖ * ‖η‖ :=
  le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (tendsto_lim hE hφ hφ1 a ξ η))
    (Eventually.of_forall fun S => bound hE hφ hφ1 S a ξ η)

include hφ1 in
lemma lim_mem (x : E) (ξ η : H) : lim hE hφ x ξ η = ⟪ξ, φ x η⟫_ℂ := by
  refine tendsto_nhds_unique (tendsto_lim hE hφ hφ1 _ ξ η) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_mem ξ, eventually_mem η] with S hξ hη
  rw [inner_big_mem, proj_of_mem S (Submodule.subset_span hξ),
    proj_of_mem S (Submodule.subset_span hη)]

include hφ1 in
lemma lim_cp {n : ℕ} (M : CStarMatrix (Fin n) (Fin n) A) (hM : 0 ≤ M) (ξ : Fin n → H) :
    0 ≤ ∑ p, ∑ q, lim hE hφ (M p q) (ξ p) (ξ q) := by
  have ht := tendsto_finsetSum Finset.univ fun p _ =>
    tendsto_finsetSum Finset.univ fun q _ => tendsto_lim hE hφ hφ1 (M p q) (ξ p) (ξ q)
  refine ge_of_tendsto' ht fun S => ?_
  exact sum_inner_nonneg_of_nonneg _ ((big hE hφ S).map_cstarMatrix_nonneg M hM) ξ

/-! ### Back to operators -/

/-- The sesquilinear form `(η, ξ) ↦ conj L(a, ξ, η)`, as a bounded form. -/
def form (a : A) : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun η ξ => starRingEnd ℂ (lim hE hφ a ξ η))
      (fun η η' ξ => by rw [lim_add_right hE hφ hφ1, map_add])
      (fun c η ξ => by rw [lim_smul_right hE hφ hφ1, map_mul, smul_eq_mul])
      (fun η ξ ξ' => by rw [lim_add_left hE hφ hφ1, map_add])
      (fun c η ξ => by
        rw [lim_smul_left hE hφ hφ1, map_mul, Complex.conj_conj, smul_eq_mul, RingHom.id_apply]))
    ‖a‖ fun η ξ => by
      simp only [LinearMap.mk₂'ₛₗ_apply, Complex.norm_conj]
      calc ‖lim hE hφ a ξ η‖ ≤ ‖a‖ * ‖ξ‖ * ‖η‖ := norm_lim_le hE hφ hφ1 a ξ η
        _ = ‖a‖ * ‖η‖ * ‖ξ‖ := by ring

/-- The operator of `L(a, ·, ·)`. -/
def op (a : A) : H →L[ℂ] H := InnerProductSpace.continuousLinearMapOfBilin (form hE hφ hφ1 a)

lemma inner_op (a : A) (ξ η : H) : ⟪ξ, op hE hφ hφ1 a η⟫_ℂ = lim hE hφ a ξ η := by
  rw [← inner_conj_symm, op, InnerProductSpace.continuousLinearMapOfBilin_apply]
  simp [form, LinearMap.mkContinuous₂_apply]

/-- The limit map `A → 𝔹(H)`. -/
def limCP : A →CP (H →L[ℂ] H) where
  toFun := op hE hφ hφ1
  map_add' a a' := ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun ξ => by
    rw [add_apply, inner_add_right]
    simp only [inner_op, lim_add hE hφ hφ1]
  map_smul' c a := ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun ξ => by
    rw [RingHom.id_apply, smul_apply, inner_smul_right]
    simp only [inner_op, lim_smul hE hφ hφ1]
  map_cstarMatrix_nonneg' n M hM := by
    refine (cstarMatrix_clm_nonneg_iff _).mpr fun ξ => ?_
    have h := lim_cp hE hφ hφ1 M hM ξ
    convert h using 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    exact inner_op hE hφ hφ1 (M p q) (ξ p) (ξ q)

lemma limCP_apply (a : A) : limCP hE hφ hφ1 a = op hE hφ hφ1 a := rfl

end Arveson

/-- **Arveson's extension theorem** (Brown–Ozawa, Theorem 1.6.1). A contractive completely positive
map `φ : E → 𝔹(H)` on an operator system `E ⊆ A` extends to a contractive completely positive map
`Φ : A → 𝔹(H)`. -/
theorem arveson_extension (hE : IsOperatorSystem E) (φ : E →ₗ[ℂ] (H →L[ℂ] H))
    (hφ : IsCompletelyPositiveOnB φ) (hφ1 : ∀ x : E, ‖φ x‖ ≤ ‖(x : A)‖) :
    ∃ Φ : A →CP (H →L[ℂ] H), (∀ x : E, Φ x = φ x) ∧ ∀ a, ‖Φ a‖ ≤ ‖a‖ := by
  have h1 : ‖φ hE.one‖ ≤ 1 := (hφ1 hE.one).trans (by rw [hE.coe_one]; exact IsOperatorSystem.norm_one_le (A := A))
  refine ⟨Arveson.limCP hE hφ h1, fun x => ?_, fun a => ?_⟩
  · refine ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun ξ => ?_
    rw [Arveson.limCP_apply, Arveson.inner_op, Arveson.lim_mem hE hφ h1]
  · rw [Arveson.limCP_apply]
    refine Arveson.opNorm_le_of_inner (norm_nonneg a) fun ξ η => ?_
    rw [Arveson.inner_op]
    exact Arveson.norm_lim_le hE hφ h1 a ξ η

end BrownOzawa
