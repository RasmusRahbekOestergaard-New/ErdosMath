import ElliottHalberstam.CharacterDiagonal

/-!
# Stage 8. Mean square over reduced residues

Orthogonality makes the character diagonal exactly the mean square of the
large-conductor wave. We transfer the estimate to the original ψ errors.
This controls an RMS over residue classes, not their maximum.
-/

open Finset
open scoped Classical

namespace ElliottHalberstam

theorem unit_character_inner {q : ℕ} [NeZero q] (χ ξ : DirichletCharacter ℂ q) :
    ∑ a : (ZMod q)ˣ, (starRingEnd ℂ) (χ a) * ξ a =
      if χ = ξ then (q.totient : ℂ) else 0 := by
  have he (a : (ZMod q)ˣ) :
      (starRingEnd ℂ) (χ a) * ξ a = (χ⁻¹ * ξ) (a : ZMod q) := by
    rw [MulChar.mul_apply, MulChar.inv_apply_eq_inv', Complex.inv_eq_conj (χ.unit_norm_eq_one a)]
  simp_rw [he]
  by_cases h : χ = ξ
  · subst ξ
    simp [MulChar.one_apply_coe, ZMod.card_units_eq_totient]
  · rw [if_neg h]
    have hn : χ⁻¹ * ξ ≠ 1 := fun e ↦ h (eq_of_inv_mul_eq_one e)
    rw [← MulChar.sum_eq_zero_of_ne_one hn]
    refine Fintype.sum_of_injective (fun a : (ZMod q)ˣ ↦ (a : ZMod q)) Units.val_injective _ _
      (fun a ha ↦ ?_) fun _ ↦ rfl
    exact MulChar.map_nonunit _ fun hu ↦ ha ⟨hu.unit, rfl⟩

/-- Parseval for an arbitrary subset of characters, including the empty set. -/
theorem character_wave_parseval {q : ℕ} [NeZero q] (S : Finset (DirichletCharacter ℂ q))
    (c : DirichletCharacter ℂ q → ℂ) :
    ∑ a : (ZMod q)ˣ, ‖∑ χ ∈ S, (starRingEnd ℂ) (χ a) * c χ‖ ^ 2 =
      q.totient * ∑ χ ∈ S, ‖c χ‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hi (z : ℂ) : (starRingEnd ℂ) ((starRingEnd ℂ) z) = z := by simp
  simp_rw [← Complex.mul_conj', map_sum, map_mul, hi, sum_mul_sum]
  calc
    _ = ∑ χ ∈ S, ∑ ξ ∈ S, c χ * (starRingEnd ℂ) (c ξ) *
        ∑ a : (ZMod q)ˣ, (starRingEnd ℂ) (χ a) * ξ a := by
      rw [sum_comm]
      refine sum_congr rfl fun χ _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun ξ _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun a _ ↦ by ring
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun χ hχ ↦ ?_
      simp_rw [unit_character_inner]
      rw [sum_eq_single_of_mem χ hχ (fun ξ _ hne ↦ by simp [Ne.symm hne])]
      simp [mul_comm]

theorem largeConductor_parseval (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] :
    ∑ a : (ZMod q)ˣ, ‖largeConductorWave x D a‖ ^ 2 =
      q.totient * characterDiagonal x D q := by
  rw [characterDiagonal, dif_neg (NeZero.ne q)]
  exact character_wave_parseval _ (fun χ ↦ psiChar x χ.primitiveCharacter)

/-- Root mean square of the original discrepancy over the φ(q) reduced classes. -/
noncomputable def residueRMS (x : ℝ) (q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    √((∑ a : (ZMod q)ˣ, (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2) /
      (q.totient : ℝ))

theorem induction_cost_le {x : ℝ} (hx : 2 < x) {q : ℕ} [NeZero q] (hq : (q : ℝ) ≤ x) :
    (q.primeFactors.card : ℝ) * Real.log (⌊x⌋₊ : ℝ) ≤ 3 * Real.log x ^ 2 := by
  have hf : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hp : q.primeFactors.card ≤ Nat.log 2 q := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    calc 2 ^ #q.primeFactors ≤ ∏ p ∈ q.primeFactors, p :=
          pow_card_le_prod _ _ _ fun p h ↦ (Nat.prime_of_mem_primeFactors h).two_le
      _ ≤ q := Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)
  have hd : (q.primeFactors.card : ℝ) ≤ 3 * Real.log x :=
    le_trans (Nat.cast_le.mpr (hp.trans (Nat.le_succ _))) (natLog_add_one_le hx hq)
  rw [sq, ← mul_assoc]
  exact mul_le_mul hd (Real.log_le_log (by positivity) (Nat.floor_le (by linarith)))
    (Real.log_natCast_nonneg _) ((Nat.cast_nonneg _).trans hd)

theorem smallConductorMass_nonneg (x : ℝ) (D q : ℕ) : 0 ≤ smallConductorMass x D q := by
  unfold smallConductorMass
  refine mul_nonneg (by positivity) (sum_nonneg fun d _ ↦ ?_)
  split
  · exact primSum_nonneg _ _
  · exact le_rfl

/-- Transfer to the original residues with a uniform error in each class. -/
theorem residueRMS_le {x : ℝ} (hx : 2 < x) (D : ℕ) {q : ℕ} [NeZero q] (hq : (q : ℝ) ≤ x) :
    residueRMS x q ≤ 2 * (diagonalRoot x D q +
      (smallConductorMass x D q + 3 * Real.log x ^ 2)) := by
  let t := smallConductorMass x D q + 3 * Real.log x ^ 2
  let w := fun a : (ZMod q)ˣ ↦ ‖largeConductorWave x D a‖ / (q.totient : ℝ)
  let e := fun a : (ZMod q)ˣ ↦ psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have ht : 0 ≤ t := add_nonneg (smallConductorMass_nonneg _ _ _) (by positivity)
  have hb (a : (ZMod q)ˣ) : |e a| ≤ w a + t := by
    have hu := (abs_sub_le_iff.mp ((primitiveWave_error x a).trans (induction_cost_le hx hq))).1
    rw [primitiveWave_split x D a] at hu
    have hv := div_le_div_of_nonneg_right
      (norm_add_le (smallConductorWave x D a) (largeConductorWave x D a)) hp.le
    rw [add_div] at hv
    unfold e w t
    linarith only [hu, hv, smallConductorWave_le x D a]
  have hw : (∑ a : (ZMod q)ˣ, w a ^ 2) / (q.totient : ℝ) = diagonalRoot x D q ^ 2 := by
    unfold w diagonalRoot
    simp_rw [div_pow]
    rw [← sum_div, largeConductor_parseval, Real.sq_sqrt (characterDiagonal_nonneg _ _ _)]
    field_simp
  have hs : ∑ a : (ZMod q)ˣ, e a ^ 2 ≤
      ∑ a : (ZMod q)ˣ, (2 * w a ^ 2 + 2 * t ^ 2) := by
    refine sum_le_sum fun a _ ↦ ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) (hb a) 2
    rw [sq_abs] at h
    nlinarith only [h, sq_nonneg (w a - t)]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card_units_eq_totient,
    nsmul_eq_mul] at hs
  have hr := diagonalRoot_nonneg x D q
  rw [residueRMS, dif_neg (NeZero.ne q)]
  change √((∑ a, e a ^ 2) / (q.totient : ℝ)) ≤ 2 * (diagonalRoot x D q + t)
  refine (Real.sqrt_le_left (by positivity)).mpr ?_
  refine (div_le_div_of_nonneg_right hs hp.le).trans ?_
  rw [add_div, mul_div_assoc, hw, mul_div_cancel_left₀ _ hp.ne']
  nlinarith [mul_nonneg hr ht, sq_nonneg (diagonalRoot x D q), sq_nonneg t]

/-- Unconditional RMS analogue of the ψ statement at every fixed level below 1. -/
theorem residueRMS_saving {θ A : ℝ} (hθ : θ < 1) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, residueRMS x q ≤ C * x / Real.log x ^ A := by
  obtain ⟨C, hC, hc⟩ := diagonalRoot_saving hθ hA
  obtain ⟨K, hK, hk⟩ := smallConductorMass_saving hA (by linarith : 0 ≤ A + A + 7)
  obtain ⟨U, hU, hu⟩ := absorb 2 hθ hA
  refine ⟨2 * (C + (K + 3 * U)), by positivity, fun x hx ↦ ?_⟩
  let D := ⌊Real.log x ^ (A + A + 7)⌋₊
  let Q := ⌊x ^ θ⌋₊
  have hx1 : 1 ≤ x := by linarith
  have hQ : (Q : ℝ) ≤ x ^ θ := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  have hQx : (Q : ℝ) ≤ x :=
    hQ.trans ((Real.rpow_le_rpow_of_exponent_le hx1 hθ.le).trans_eq (Real.rpow_one x))
  have hD : (D : ℝ) ≤ Real.log x ^ (A + A + 7) :=
    Nat.floor_le (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hi : ∑ _q ∈ Icc 1 Q, 3 * Real.log x ^ 2 ≤ 3 * U * x / Real.log x ^ A := by
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    calc
      _ = 3 * (Real.log x ^ 2 * Q) := by ring
      _ ≤ 3 * (U * (x / Real.log x ^ A)) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hQ (by positivity)).trans (hu x hx)) (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, 2 * (diagonalRoot x D q +
          (smallConductorMass x D q + 3 * Real.log x ^ 2)) := by
      refine sum_le_sum fun q hq ↦ ?_
      obtain ⟨h1, h2⟩ := mem_Icc.mp hq
      have : NeZero q := ⟨by omega⟩
      exact residueRMS_le hx D ((Nat.cast_le.mpr h2).trans hQx)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib]
      have h := hc x hx
      change ∑ q ∈ Icc 1 Q, diagonalRoot x D q ≤ _ at h
      refine (mul_le_mul_of_nonneg_left (add_le_add h (add_le_add (hk x hx D Q hD hQx) hi))
        (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
      ring

/-! ## Recovering a maximum after discarding exceptional residues -/

/-- Reduced residues whose error exceeds (log x)^B times the RMS. -/
noncomputable def exceptionalResidues (x B : ℝ) (q : ℕ) [NeZero q] : Finset (ZMod q)ˣ :=
  univ.filter fun a ↦ Real.log x ^ B * residueRMS x q <
    |psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)|

/-- At each modulus at most a fraction (log x)^(-2B) is discarded. -/
theorem exceptionalResidues_card {x : ℝ} (hx : 2 < x) (B : ℝ) (q : ℕ) [NeZero q] :
    ((exceptionalResidues x B q).card : ℝ) * (Real.log x ^ B) ^ 2 ≤ q.totient := by
  let S := exceptionalResidues x B q
  let e := fun a : (ZMod q)ˣ ↦ psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hr : 0 ≤ residueRMS x q := by rw [residueRMS, dif_neg (NeZero.ne q)]; positivity
  have he : ∑ a, e a ^ 2 = q.totient * residueRMS x q ^ 2 := by
    rw [residueRMS, dif_neg (NeZero.ne q)]
    change ∑ a, e a ^ 2 = (q.totient : ℝ) * √((∑ a, e a ^ 2) / (q.totient : ℝ)) ^ 2
    rw [Real.sq_sqrt (div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) hp.le),
      mul_div_cancel₀ _ hp.ne']
  by_cases hs : S.Nonempty
  · have hb (a) (ha : a ∈ S) : (Real.log x ^ B * residueRMS x q) ^ 2 < e a ^ 2 := by
      have hh : Real.log x ^ B * residueRMS x q < |e a| := (mem_filter.mp ha).2
      have := pow_lt_pow_left₀ hh (by positivity) (by decide : (2 : ℕ) ≠ 0)
      rwa [sq_abs] at this
    have h : ∑ _a ∈ S, (Real.log x ^ B * residueRMS x q) ^ 2 <
        (q.totient : ℝ) * residueRMS x q ^ 2 := by
      rw [← he]
      exact lt_of_lt_of_le (sum_lt_sum_of_nonempty hs hb)
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _)
    rw [sum_const, nsmul_eq_mul, mul_pow, ← mul_assoc] at h
    exact (lt_of_mul_lt_mul_right h (sq_nonneg _)).le
  · change (S.card : ℝ) * _ ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs]
    simp

/-- Maximum error after zeroing the exceptional reduced residues. -/
noncomputable def trimmedError (x B : ℝ) (q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ⨆ a : (ZMod q)ˣ, if a ∈ exceptionalResidues x B q then (0 : ℝ)
      else |psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)|

/-- Unconditional maximum after removing the stated exceptional fraction.
The removed classes may depend on both x and q. -/
theorem trimmedError_saving {θ A B : ℝ} (hθ : θ < 1) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, trimmedError x B q ≤ C * x / Real.log x ^ A := by
  obtain ⟨C, hC, hc⟩ := residueRMS_saving hθ (show 0 < A + B by linarith)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  calc
    _ ≤ ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, Real.log x ^ B * residueRMS x q := by
      refine sum_le_sum fun q hq ↦ ?_
      have := (mem_Icc.mp hq).1
      have : NeZero q := ⟨by omega⟩
      rw [trimmedError, dif_neg (NeZero.ne q)]
      refine ciSup_le fun a ↦ ?_
      split
      · rw [residueRMS, dif_neg (NeZero.ne q)]
        positivity
      · rename_i ha
        exact le_of_not_gt fun h ↦ ha (mem_filter.mpr ⟨mem_univ _, h⟩)
    _ ≤ Real.log x ^ B * (C * x / Real.log x ^ (A + B)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hc x hx) (by positivity)
    _ = _ := by
      rw [Real.rpow_add hL]
      field_simp

end ElliottHalberstam
