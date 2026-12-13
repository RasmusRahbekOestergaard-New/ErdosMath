import ElliottHalberstam.PrimitiveCancellation
import ElliottHalberstam.SiegelTheorem

/-!
# Removing small conductors from the primitive cancellation criterion

The cutoff applies to the conductor of the character, even for characters
induced to much larger moduli. We take absolute values term by term only on
the discarded part. The remaining sum retains all phases modulo q.
-/

open Finset
open scoped Classical

namespace ElliottHalberstam

/-- Part of the primitive wave with conductor strictly greater than D. -/
noncomputable def largeConductorWave (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q]
    (a : (ZMod q)ˣ) : ℂ :=
  ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q) with D < χ.conductor,
    (starRingEnd ℂ) (χ a) * psiChar x χ.primitiveCharacter

/-- The dropped terms, with the boundary conductor D included. -/
noncomputable def smallConductorWave (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q]
    (a : (ZMod q)ˣ) : ℂ :=
  ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q) with χ.conductor ≤ D,
    (starRingEnd ℂ) (χ a) * psiChar x χ.primitiveCharacter

theorem primitiveWave_split (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    primitiveWave x a = smallConductorWave x D a + largeConductorWave x D a := by
  unfold primitiveWave smallConductorWave largeConductorWave
  symm
  simpa only [not_le] using sum_filter_add_sum_filter_not
    (univ.erase (1 : DirichletCharacter ℂ q)) (fun χ ↦ χ.conductor ≤ D)
    (fun χ ↦ (starRingEnd ℂ) (χ a) * psiChar x χ.primitiveCharacter)

/-- Maximum over all reduced residues, retaining the complex sum inside the norm. -/
noncomputable def ELarge (x : ℝ) (D q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ⨆ a : (ZMod q)ˣ, ‖largeConductorWave x D a‖ / (q.totient : ℝ)

/-- Absolute majorant for the discarded part after grouping by conductor. -/
noncomputable def smallConductorMass (x : ℝ) (D q : ℕ) : ℝ :=
  (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors with 2 ≤ d,
    if d ≤ D then primSum ⌊x⌋₊ d else 0

/-- Each inducing primitive character occurs at most once at modulus q. -/
theorem smallConductorWave_le (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    ‖smallConductorWave x D a‖ / (q.totient : ℝ) ≤ smallConductorMass x D q := by
  let G : CharPair → ℝ := fun s ↦ if s.1 ≤ D then ‖psiChar x s.2‖ else 0
  have hG (s) : 0 ≤ G s := by unfold G; split <;> positivity
  rw [smallConductorMass, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), G (primitivePair χ) := by
      unfold smallConductorWave
      refine (norm_sum_le _ _).trans ?_
      rw [sum_filter]
      refine sum_le_sum fun χ _ ↦ ?_
      simp only [G, primitivePair, norm_mul, RCLike.norm_conj, χ.unit_norm_eq_one a, one_mul]
      exact le_rfl
    _ ≤ _ := by
      refine (sum_ne_one_le_sum_divisors G hG).trans ?_
      refine sum_le_sum fun d _ ↦ ?_
      by_cases hd : d ≤ D
      · simp only [G, hd, if_true]
        exact le_rfl
      · simp [G, hd]

/-- Comparing the maxima does not require the maximising residues to agree. -/
theorem abs_EPrimitive_sub_ELarge_le (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] :
    |EPrimitive x q - ELarge x D q| ≤ smallConductorMass x D q := by
  let F := fun a : (ZMod q)ˣ ↦ ‖primitiveWave x a‖ / (q.totient : ℝ)
  let G := fun a : (ZMod q)ˣ ↦ ‖largeConductorWave x D a‖ / (q.totient : ℝ)
  have he : EPrimitive x q = ⨆ a, F a := by rw [EPrimitive, dif_neg (NeZero.ne q)]
  have hl : ELarge x D q = ⨆ a, G a := by rw [ELarge, dif_neg (NeZero.ne q)]
  have hb (a : (ZMod q)ˣ) : |F a - G a| ≤ smallConductorMass x D q := by
    unfold F G
    rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg q.totient : (0 : ℝ) ≤ _)]
    refine le_trans (div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) (Nat.cast_nonneg _)) ?_
    rw [primitiveWave_split x D a, add_sub_cancel_right]
    exact smallConductorWave_le x D a
  rw [he, hl, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun a ↦ ?_
    linarith [(abs_sub_le_iff.mp (hb a)).1, le_ciSup (Set.finite_range G).bddAbove a]
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun a ↦ ?_
    linarith [(abs_sub_le_iff.mp (hb a)).2, le_ciSup (Set.finite_range F).bddAbove a]

/-- A finite estimate for arbitrary Q and D, including D = 0 and D > Q. -/
theorem sum_smallConductorMass_le (x : ℝ) (D Q : ℕ) :
    ∑ q ∈ Icc 1 Q, smallConductorMass x D q ≤
      (∑ k ∈ Icc 1 Q, (k.totient : ℝ)⁻¹) * ∑ d ∈ Icc 2 D, (d : ℝ) * EPsi x d := by
  let P := fun d : ℕ ↦ if d ≤ D then primSum ⌊x⌋₊ d else 0
  have hP (d) : 0 ≤ P d := by
    unfold P
    split
    · exact primSum_nonneg _ _
    · exact le_rfl
  refine (sum_divisors_weight_le Q P hP).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ ↦ by positivity)
  calc
    _ = ∑ d ∈ Icc 2 Q with d ≤ D, (d.totient : ℝ)⁻¹ * primSum ⌊x⌋₊ d := by
      rw [sum_filter]
      refine sum_congr rfl fun d _ ↦ ?_
      by_cases h : d ≤ D <;> simp [P, h]
    _ ≤ ∑ d ∈ Icc 2 D, (d.totient : ℝ)⁻¹ * primSum ⌊x⌋₊ d := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ ↦
        mul_nonneg (by positivity) (primSum_nonneg _ _)
      intro d hd
      obtain ⟨h, hd⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp h).1, hd⟩
    _ ≤ _ := sum_le_sum fun _ hd ↦ primSum_small_le (mem_Icc.mp hd).1 x

/-- The dropped mass saves any fixed power of log x, uniformly in Q ≤ x
and D ≤ (log x)^B. The Siegel–Walfisz exponent pays for D² and the sum of
reciprocal totients. -/
theorem smallConductorMass_saving {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ K > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ D Q : ℕ, (D : ℝ) ≤ Real.log x ^ B → (Q : ℝ) ≤ x →
      ∑ q ∈ Icc 1 Q, smallConductorMass x D q ≤ K * x / Real.log x ^ A := by
  obtain ⟨C, hC, hsw⟩ := siegelWalfisz (A + B + B + 2) (by linarith)
  refine ⟨8 * C, by positivity, fun x hx D Q hD hQ ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  let w := C * x / Real.log x ^ (A + B + B + 2)
  have hw : 0 ≤ w := by unfold w; positivity
  have hs : ∑ d ∈ Icc 2 D, (d : ℝ) * EPsi x d ≤ Real.log x ^ B * (Real.log x ^ B * w) := by
    calc
      _ ≤ ∑ _d ∈ Icc 2 D, Real.log x ^ B * w := by
        refine sum_le_sum fun d hd ↦ ?_
        obtain ⟨hd₁, hd₂⟩ := mem_Icc.mp hd
        exact mul_le_mul ((Nat.cast_le.mpr hd₂).trans hD) (hsw x hx d (by omega))
          (EPsi_nonneg x d) (by positivity)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
        exact mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr (by omega : D + 1 - 2 ≤ D)).trans hD) (by positivity)
  refine (sum_smallConductorMass_le x D Q).trans ?_
  calc
    _ ≤ 8 * Real.log x ^ 2 * (Real.log x ^ B * (Real.log x ^ B * w)) :=
      mul_le_mul (sum_inv_totient_le_sq hx hQ) hs
        (sum_nonneg fun d _ ↦ mul_nonneg (Nat.cast_nonneg d) (EPsi_nonneg x d)) (by positivity)
    _ = _ := by
      unfold w
      rw [Real.rpow_add hL, Real.rpow_add hL, Real.rpow_add hL, Real.rpow_two]
      field_simp

/-- Even the sum of absolute changes in the maxima is negligible. -/
theorem sum_abs_EPrimitive_sub_ELarge_saving {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ K > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ D Q : ℕ, (D : ℝ) ≤ Real.log x ^ B → (Q : ℝ) ≤ x →
      ∑ q ∈ Icc 1 Q, |EPrimitive x q - ELarge x D q| ≤ K * x / Real.log x ^ A := by
  obtain ⟨K, hK, hb⟩ := smallConductorMass_saving hA hB
  refine ⟨K, hK, fun x hx D Q hD hQ ↦ ?_⟩
  refine le_trans (sum_le_sum ?_) (hb x hx D Q hD hQ)
  intro q hq
  have h := (mem_Icc.mp hq).1
  have : NeZero q := ⟨by omega⟩
  exact abs_EPrimitive_sub_ELarge_le x D

/-- A single log-saving target with the small conductors removed. -/
def LargeConductorBound (θ A B : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
    ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, ELarge x ⌊Real.log x ^ B⌋₊ q ≤ C * x / Real.log x ^ A

/-- The transfer preserves both θ and A. In particular B may depend on both. -/
theorem primitiveBound_iff_largeConductorBound {θ A B : ℝ}
    (hθ : θ < 1) (hA : 0 < A) (hB : 0 ≤ B) :
    (∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPrimitive x q ≤ C * x / Real.log x ^ A) ↔
      LargeConductorBound θ A B := by
  obtain ⟨K, hK, hb⟩ := sum_abs_EPrimitive_sub_ELarge_saving hA hB
  have he (x : ℝ) (hx : 2 < x) :
      |(∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPrimitive x q) -
        ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, ELarge x ⌊Real.log x ^ B⌋₊ q| ≤
        K * x / Real.log x ^ A := by
    have hx1 : 1 ≤ x := by linarith
    have hf := Nat.floor_le (Real.rpow_nonneg (by linarith : 0 ≤ x) θ)
    have hQ : (⌊x ^ θ⌋₊ : ℝ) ≤ x :=
      hf.trans ((Real.rpow_le_rpow_of_exponent_le hx1 hθ.le).trans_eq (Real.rpow_one x))
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans
      (hb x hx _ _ (Nat.floor_le (Real.rpow_nonneg (Real.log_nonneg hx1) B)) hQ)
  constructor
  · rintro ⟨C, hC, hc⟩
    refine ⟨C + K, by positivity, fun x hx ↦ ?_⟩
    rw [add_mul, add_div]
    linarith only [hc x hx, (abs_sub_le_iff.mp (he x hx)).2]
  · rintro ⟨C, hC, hc⟩
    refine ⟨C + K, by positivity, fun x hx ↦ ?_⟩
    rw [add_mul, add_div]
    linarith only [hc x hx, (abs_sub_le_iff.mp (he x hx)).1]

/-- At each fixed level the cutoff exponent can be prescribed in advance. -/
theorem ehLevelPsi_iff_largeConductor {θ B : ℝ} (hθ : θ < 1) (hB : 0 ≤ B) :
    EHLevelPsi θ ↔ ∀ A : ℝ, 0 < A → LargeConductorBound θ A B := by
  rw [ehLevelPsi_iff_primitiveCancellation hθ]
  exact ⟨fun h A hA ↦ (primitiveBound_iff_largeConductorBound hθ hA hB).mp (h A hA),
    fun h A hA ↦ (primitiveBound_iff_largeConductorBound hθ hA hB).mpr (h A hA)⟩

/-- A check in the known range, with no analytic hypothesis. -/
theorem largeConductor_below_half {θ A B : ℝ} (hθ : θ < 1 / 2) (hA : 0 < A) (hB : 0 ≤ B) :
    LargeConductorBound θ A B :=
  (ehLevelPsi_iff_largeConductor (by linarith : θ < 1) hB).mp
    (bombieriVinogradovPsi θ hθ) A hA

/-- **Stage 7.** It suffices to prove a large-conductor estimate for each
level strictly between 1/2 and 1 and each A > 0. The cutoff exponent B > 0
may depend on θ and A, but must be fixed before x is chosen. The endpoint
θ = 1/2 follows by monotonicity from any larger level. -/
theorem elliottHalberstamConjecture_iff_largeConductor :
    ElliottHalberstamConjecture ↔
      ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → ∀ A : ℝ, 0 < A →
        ∃ B : ℝ, 0 < B ∧ LargeConductorBound θ A B := by
  rw [elliottHalberstamConjecture_iff_psi]
  constructor
  · intro h θ _ hθ A hA
    exact ⟨1, one_pos, (ehLevelPsi_iff_largeConductor hθ zero_le_one).mp (h θ hθ) A hA⟩
  · intro h θ hθ
    by_cases hhalf : θ < 1 / 2
    · exact bombieriVinogradovPsi θ hhalf
    let t := (θ + 1) / 2
    have ht : t < 1 := by unfold t; linarith
    have ht' : 1 / 2 < t := by unfold t; linarith
    refine EHLevelPsi.mono (by unfold t; linarith : θ ≤ t) ?_
    rw [ehLevelPsi_iff_primitiveCancellation ht]
    intro A hA
    obtain ⟨B, hB, hlarge⟩ := h t ht' ht A hA
    exact (primitiveBound_iff_largeConductorBound ht hA hB.le).mpr hlarge

/-! ## Restriction to large moduli as well -/

theorem ELarge_nonneg (x : ℝ) (D q : ℕ) : 0 ≤ ELarge x D q := by
  by_cases h : q = 0
  · simp [ELarge, h]
  · have : NeZero q := ⟨h⟩
    rw [ELarge, dif_neg h]
    exact Real.iSup_nonneg fun _ ↦ div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)

/-- Restrict the large-conductor estimate to the moduli x^σ < q ≤ x^θ. -/
def LargeConductorTail (σ θ A B : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
    ∑ q ∈ Ioc ⌊x ^ σ⌋₊ ⌊x ^ θ⌋₊, ELarge x ⌊Real.log x ^ B⌋₊ q ≤
      C * x / Real.log x ^ A

/-- Bombieri–Vinogradov pays for all moduli up to x^σ, with the same
conductor cutoff as in the target. -/
theorem largeConductorBound_iff_tail {σ θ A B : ℝ} (hσ : σ < 1 / 2)
    (hA : 0 < A) (hB : 0 ≤ B) :
    LargeConductorBound θ A B ↔ LargeConductorTail σ θ A B := by
  constructor
  · rintro ⟨C, hC, hc⟩
    refine ⟨C, hC, fun x hx ↦ ?_⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ ↦ ELarge_nonneg _ _ q)) (hc x hx)
    intro q hq
    simp only [mem_Ioc, mem_Icc] at hq ⊢
    omega
  · rintro ⟨C, hC, hc⟩
    obtain ⟨K, hK, hk⟩ := largeConductor_below_half hσ hA hB
    refine ⟨K + C, by positivity, fun x hx ↦ ?_⟩
    let L := ⌊x ^ σ⌋₊
    let U := ⌊x ^ θ⌋₊
    have hd : Disjoint (Icc 1 L) (Ioc L U) := by
      rw [disjoint_left]
      intro q h₁ h₂
      exact (not_lt.mpr (mem_Icc.mp h₁).2) (mem_Ioc.mp h₂).1
    have hs : Icc 1 U ⊆ Icc 1 L ∪ Ioc L U := by
      intro q hq
      simp only [mem_union, mem_Icc, mem_Ioc] at hq ⊢
      omega
    refine (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ ↦ ELarge_nonneg _ _ q)).trans ?_
    rw [sum_union hd, add_mul, add_div]
    exact add_le_add (hk x hx) (hc x hx)

/-- Final target for any chosen σ < 1/2. Neither small moduli nor
characters of polylogarithmic conductor need to be estimated again. -/
theorem elliottHalberstamConjecture_iff_largeConductorTail {σ : ℝ} (hσ : σ < 1 / 2) :
    ElliottHalberstamConjecture ↔
      ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → ∀ A : ℝ, 0 < A →
        ∃ B : ℝ, 0 < B ∧ LargeConductorTail σ θ A B := by
  rw [elliottHalberstamConjecture_iff_largeConductor]
  constructor
  · intro h θ h₁ h₂ A hA
    obtain ⟨B, hB, hb⟩ := h θ h₁ h₂ A hA
    exact ⟨B, hB, (largeConductorBound_iff_tail hσ hA hB.le).mp hb⟩
  · intro h θ h₁ h₂ A hA
    obtain ⟨B, hB, hb⟩ := h θ h₁ h₂ A hA
    exact ⟨B, hB, (largeConductorBound_iff_tail hσ hA hB.le).mpr hb⟩

end ElliottHalberstam
