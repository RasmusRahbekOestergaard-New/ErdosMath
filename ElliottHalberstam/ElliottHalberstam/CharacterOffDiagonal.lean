import ElliottHalberstam.CharacterDiagonal

/-!
# Stage 8. The remaining distinct-character correlations

The diagonal has arbitrary logarithmic saving for B = 2A + 7. The
Elliott–Halberstam conjecture is equivalent to controlling the positive
part of the off-diagonal at this prescribed cutoff. No bound on the
maximum of these correlations above level 1/2 is assumed or proved here.
-/

open Finset
open scoped Classical

namespace ElliottHalberstam

/-- Ordered pairs of distinct indices. The real part is taken after summation. -/
noncomputable def crossTerms {ι : Type*} (S : Finset ι) (f : ι → ℂ) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S.erase i, f i * (starRingEnd ℂ) (f j)).re

theorem norm_sum_sq_split {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ S, f i‖ ^ 2 = (∑ i ∈ S, ‖f i‖ ^ 2) + crossTerms S f := by
  have he : ((‖∑ i ∈ S, f i‖ ^ 2 : ℝ) : ℂ) =
      ((∑ i ∈ S, ‖f i‖ ^ 2 : ℝ) : ℂ) +
        ∑ i ∈ S, ∑ j ∈ S.erase i, f i * (starRingEnd ℂ) (f j) := by
    push_cast
    simp_rw [← Complex.mul_conj', map_sum, sum_mul_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    exact (add_sum_erase S (fun j ↦ f i * (starRingEnd ℂ) (f j)) hi).symm
  simpa only [Complex.ofReal_re, Complex.add_re, crossTerms] using congrArg Complex.re he

/-- The signed correlation of different characters at one reduced residue. -/
noncomputable def characterCross (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) : ℝ :=
  crossTerms ((univ.erase (1 : DirichletCharacter ℂ q)).filter (fun χ ↦ D < χ.conductor))
    (fun χ ↦ (starRingEnd ℂ) (χ a) * psiChar x χ.primitiveCharacter)

theorem largeConductorWave_sq (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    ‖largeConductorWave x D a‖ ^ 2 = characterDiagonal x D q + characterCross x D a := by
  rw [largeConductorWave, norm_sum_sq_split, characterDiagonal, dif_neg (NeZero.ne q)]
  unfold characterCross
  simp only [norm_mul, RCLike.norm_conj, DirichletCharacter.unit_norm_eq_one, one_mul]

/-- Maximum square root of the positive part of the signed off-diagonal.
Taking absolute values of individual pairs would destroy cancellation. -/
noncomputable def EOff (x : ℝ) (D q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ⨆ a : (ZMod q)ˣ, √(max 0 (characterCross x D a)) / (q.totient : ℝ)

/-- The off-diagonal captures the large wave to within one diagonal root. -/
theorem offDiagonal_sandwich (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] :
    EOff x D q ≤ ELarge x D q ∧ ELarge x D q ≤ EOff x D q + diagonalRoot x D q := by
  let F := fun a : (ZMod q)ˣ ↦ ‖largeConductorWave x D a‖ / (q.totient : ℝ)
  let G := fun a : (ZMod q)ˣ ↦ √(max 0 (characterCross x D a)) / (q.totient : ℝ)
  have he : ELarge x D q = ⨆ a, F a := by rw [ELarge, dif_neg (NeZero.ne q)]
  have hg : EOff x D q = ⨆ a, G a := by rw [EOff, dif_neg (NeZero.ne q)]
  have hd := characterDiagonal_nonneg x D q
  rw [he, hg]
  constructor
  · refine ciSup_le fun a ↦ le_trans ?_ (le_ciSup (Set.finite_range F).bddAbove a)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    apply (Real.sqrt_le_left (norm_nonneg _)).mpr
    exact max_le (sq_nonneg _) (by rw [largeConductorWave_sq]; exact le_add_of_nonneg_left hd)
  · refine ciSup_le fun a ↦ le_trans ?_ (add_le_add (le_ciSup (Set.finite_range G).bddAbove a) le_rfl)
    unfold G F diagonalRoot
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [largeConductorWave_sq, add_sq, Real.sq_sqrt (le_max_left _ _), Real.sq_sqrt hd]
    linarith only [le_max_right (0 : ℝ) (characterCross x D a),
      show 0 ≤ 2 * √(max 0 (characterCross x D a)) * √(characterDiagonal x D q) by positivity]

/-- Only the off-diagonal on the remaining moduli, with prescribed exponent 2A+7. -/
def OffDiagonalTail (σ θ A : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
    ∑ q ∈ Ioc ⌊x ^ σ⌋₊ ⌊x ^ θ⌋₊, EOff x ⌊Real.log x ^ (A + A + 7)⌋₊ q ≤
      C * x / Real.log x ^ A

theorem largeConductorTail_iff_offDiagonalTail {σ θ A : ℝ} (hθ : θ < 1) (hA : 0 < A) :
    LargeConductorTail σ θ A (A + A + 7) ↔ OffDiagonalTail σ θ A := by
  constructor
  · rintro ⟨C, hC, hc⟩
    refine ⟨C, hC, fun x hx ↦ ?_⟩
    refine le_trans (sum_le_sum ?_) (hc x hx)
    intro q hq
    have := (mem_Ioc.mp hq).1
    have : NeZero q := ⟨by omega⟩
    exact (offDiagonal_sandwich x _).1
  · rintro ⟨C, hC, hc⟩
    obtain ⟨K, hK, hk⟩ := diagonalRoot_saving hθ hA
    refine ⟨C + K, by positivity, fun x hx ↦ ?_⟩
    let D := ⌊Real.log x ^ (A + A + 7)⌋₊
    let S := Ioc ⌊x ^ σ⌋₊ ⌊x ^ θ⌋₊
    have hd : ∑ q ∈ S, diagonalRoot x D q ≤ K * x / Real.log x ^ A := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_
        (fun q _ _ ↦ diagonalRoot_nonneg x D q)) (hk x hx)
      intro q hq
      simp only [S, mem_Ioc, mem_Icc] at hq ⊢
      omega
    calc
      _ ≤ ∑ q ∈ S, (EOff x D q + diagonalRoot x D q) := by
        refine sum_le_sum fun q hq ↦ ?_
        have := (mem_Ioc.mp hq).1
        have : NeZero q := ⟨by omega⟩
        exact (offDiagonal_sandwich x D).2
      _ ≤ _ := by
        rw [sum_add_distrib, add_mul, add_div]
        exact add_le_add (hc x hx) hd

/-- The ψ level is equivalent to the off-diagonal target at every saving exponent. -/
theorem ehLevelPsi_iff_offDiagonalTail {σ θ : ℝ} (hσ : σ < 1 / 2) (hθ : θ < 1) :
    EHLevelPsi θ ↔ ∀ A : ℝ, 0 < A → OffDiagonalTail σ θ A := by
  rw [ehLevelPsi_iff_primitiveCancellation hθ]
  have he (A : ℝ) (hA : 0 < A) :=
    ((primitiveBound_iff_largeConductorBound hθ hA (by linarith : 0 ≤ A + A + 7)).trans
      (largeConductorBound_iff_tail hσ hA (by linarith : 0 ≤ A + A + 7))).trans
      (largeConductorTail_iff_offDiagonalTail hθ hA)
  exact ⟨fun h A hA ↦ (he A hA).mp (h A hA), fun h A hA ↦ (he A hA).mpr (h A hA)⟩

/-- **Stage 8.** All remaining cancellation is between distinct characters. -/
theorem elliottHalberstamConjecture_iff_offDiagonalTail {σ : ℝ} (hσ : σ < 1 / 2) :
    ElliottHalberstamConjecture ↔
      ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → ∀ A : ℝ, 0 < A → OffDiagonalTail σ θ A := by
  rw [elliottHalberstamConjecture_iff_psi]
  constructor
  · exact fun h θ _ ht ↦ (ehLevelPsi_iff_offDiagonalTail hσ ht).mp (h θ ht)
  · intro h θ hθ
    by_cases hhalf : θ < 1 / 2
    · exact bombieriVinogradovPsi θ hhalf
    let t := (θ + 1) / 2
    have ht : t < 1 := by unfold t; linarith
    have ht' : 1 / 2 < t := by unfold t; linarith
    exact EHLevelPsi.mono (by unfold t; linarith : θ ≤ t)
      ((ehLevelPsi_iff_offDiagonalTail hσ ht).mpr (h t ht' ht))

end ElliottHalberstam
