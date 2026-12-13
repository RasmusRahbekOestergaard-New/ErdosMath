import ElliottHalberstam.SiegelRealZeros
import ElliottHalberstam.SiegelWalfiszChar

/-!
# Siegel's theorem

For every `ε > 0` there is `c > 0` with `L(1, χ) ≥ c q^{-ε}` for every real non-principal
character `χ` mod `q` (`siegel`).  The constant is not effective: the proof distinguishes whether
or not some real character has `ζ(β) L(β, χ₁) > 0` at a point `β < 1` close to `1`.

The proof is Estermann's.

* If `Re (ζ(β) L(β, χ)) ≤ 0` then `1 − β ≤ C q^{8 (1 − β)} L(1, χ)` (`exists_two_bound`,
  from `ζ(s) L(s, χ)`).
* If `L(β, χ₁) = 0` and `χ₁ χ₂` is not principal, then
  `1 − β ≤ C (q₁ q₂)^{16 (1 − β)} L(1, χ₁) L(1, χ₂) L(1, χ₁ χ₂)` (`exists_four_bound`, from
  `ζ(s) L(s, χ₁) L(s, χ₂) L(s, χ₁ χ₂)`).

With `siegelWalfisz_of_siegel` and `bombieriVinogradovPi_of_siegel` this gives the
Siegel–Walfisz theorem and the Bombieri–Vinogradov theorem unconditionally.
-/

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter

namespace ElliottHalberstam

theorem sphere_re_norm {s : ℂ} (hs : s ∈ Metric.sphere (2 : ℂ) (3 / 2)) :
    1 / 2 ≤ s.re ∧ ‖s‖ ≤ 7 / 2 := by
  have hn : ‖s - 2‖ = 3 / 2 := by rwa [mem_sphere_iff_norm] at hs
  constructor
  · have h1 := Complex.abs_re_le_norm (s - 2)
    rw [hn] at h1
    have h2 := (abs_le.mp h1).1
    have h3 : (s - 2).re = s.re - 2 := by simp
    rw [h3] at h2
    linarith
  · have h := norm_add_le (s - 2) 2
    rw [sub_add_cancel, hn] at h
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2] at h
    linarith

theorem mul_rpow_le {A x e : ℝ} (hA : 1 ≤ A) (hx : 0 ≤ x) (he1 : e ≤ 1) :
    (A * x) ^ e ≤ A * x ^ e := by
  rw [Real.mul_rpow (by linarith) hx]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le hA he1).trans_eq (Real.rpow_one A))
    (Real.rpow_nonneg hx _)

/-- **Estermann's inequality for `ζ(s) L(s, χ)`.** -/
theorem exists_two_bound :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
      ∀ β : ℝ, 7 / 8 ≤ β → β < 1 → (riemannZeta β * LFunction χ β).re ≤ 0 →
      1 - β ≤ C * (q : ℝ) ^ (8 * (1 - β)) * ‖LFunction χ 1‖ := by
  obtain ⟨C0, hC0, h0⟩ := exists_residue_lower_bound
  obtain ⟨K, hK, hKb⟩ := exists_norm_LFunction_char_le_of_half_le_re
  set K' : ℝ := max K 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  have hKK' : K ≤ K' := le_max_left _ _
  refine ⟨C0 * (4 * K'), by positivity, fun q _ χ hχ hχ2 β hβ hβ1 hneg ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  obtain ⟨l, hl, hl1⟩ := LFunction_one_pos hχ hχ2
  have hnorm : ‖LFunction χ 1‖ = l := by
    rw [hl1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
  have hbd : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖s‖ ≤ 7 / 2 → ‖LFunction χ s‖ ≤ 4 * K' * q := by
    intro s hs hs2
    refine (hKb q χ hχ s hs).trans ?_
    have h1 : K * q * ‖s‖ ≤ K' * q * (7 / 2) := by gcongr
    have h2 : (0 : ℝ) ≤ K' * q := by positivity
    linarith
  have hlB : l ≤ 4 * K' * q := by
    rw [← hnorm]; exact hbd 1 (by norm_num) (by norm_num)
  have hB1 : 1 ≤ 4 * K' * q := by nlinarith
  have h := h0 (zetaMul χ) (zetaMul_nonneg hχ2) (isMultiplicative_zetaMul χ).map_one
    (fun s hs ↦ LSeriesSummable_zetaMul χ hs) (LFunction χ) (differentiable_LFunction hχ)
    (fun s hs ↦ LSeries_zetaMul χ hs) l (4 * K' * q) hl.le hl1 hB1 hlB
    (fun s hs ↦ hbd s (sphere_re_norm hs).1 (sphere_re_norm hs).2) β hβ hβ1 hneg
  have hpow := mul_rpow_le (A := 4 * K') (x := q) (e := 8 * (1 - β)) (by linarith)
    (by linarith) (by linarith)
  rw [hnorm]
  have hl0 := hl.le
  calc 1 - β ≤ C0 * (4 * K' * q) ^ (8 * (1 - β)) * l := h
    _ ≤ C0 * (4 * K' * (q : ℝ) ^ (8 * (1 - β))) * l := by gcongr
    _ = C0 * (4 * K') * (q : ℝ) ^ (8 * (1 - β)) * l := by ring

/-- **Estermann's inequality for `ζ(s) L(s, χ₁) L(s, χ₂) L(s, χ₁χ₂)`.** -/
theorem exists_four_bound :
    ∃ C > (0 : ℝ), ∀ (q1 : ℕ) [NeZero q1] (χ1 : DirichletCharacter ℂ q1) (q2 : ℕ) [NeZero q2]
      (χ2 : DirichletCharacter ℂ q2) (q3 : ℕ) [NeZero q3] (χ3 : DirichletCharacter ℂ q3),
      χ1 ≠ 1 → χ1 ^ 2 = 1 → χ2 ≠ 1 → χ2 ^ 2 = 1 → χ3 ≠ 1 → χ3 ^ 2 = 1 →
      (∀ n : ℕ, χ3 n = χ1 n * χ2 n) → (q3 : ℝ) ≤ q1 * q2 →
      ∀ β : ℝ, 7 / 8 ≤ β → β < 1 → LFunction χ1 β = 0 →
      1 - β ≤ C * ((q1 : ℝ) * q2) ^ (16 * (1 - β))
        * (‖LFunction χ1 1‖ * ‖LFunction χ2 1‖ * ‖LFunction χ3 1‖) := by
  obtain ⟨C0, hC0, h0⟩ := exists_residue_lower_bound
  obtain ⟨K, hK, hKb⟩ := exists_norm_LFunction_char_le_of_half_le_re
  set A : ℝ := 4 * max K 1 with hA
  have hK'1 : 1 ≤ max K 1 := le_max_right _ _
  have hKK' : K ≤ max K 1 := le_max_left _ _
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  refine ⟨C0 * A ^ 3, by positivity, fun q1 _ χ1 q2 _ χ2 q3 _ χ3 hχ1 hχ1sq hχ2 hχ2sq hχ3 hχ3sq
    h3 hq3 β hβ hβ1 hzero ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q1 := by exact_mod_cast (NeZero.one_le : 1 ≤ q1)
  have hq2 : (1 : ℝ) ≤ q2 := by exact_mod_cast (NeZero.one_le : 1 ≤ q2)
  have hq3' : (1 : ℝ) ≤ q3 := by exact_mod_cast (NeZero.one_le : 1 ≤ q3)
  set Q : ℝ := (q1 : ℝ) * q2 with hQ
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hq1 hq2
  obtain ⟨l1, hl1, hL1⟩ := LFunction_one_pos hχ1 hχ1sq
  obtain ⟨l2, hl2, hL2⟩ := LFunction_one_pos hχ2 hχ2sq
  obtain ⟨l3, hl3, hL3⟩ := LFunction_one_pos hχ3 hχ3sq
  have hnorm : ∀ {l : ℝ}, 0 < l → ‖((l : ℝ) : ℂ)‖ = l := fun {l} hl ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
  have hbd : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ s : ℂ,
      1 / 2 ≤ s.re → ‖s‖ ≤ 7 / 2 → ‖LFunction χ s‖ ≤ A * q := by
    intro q _ χ hχ s hs hs2
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
    refine (hKb q χ hχ s hs).trans ?_
    have h1 : K * q * ‖s‖ ≤ max K 1 * q * (7 / 2) := by gcongr
    have h2 : (0 : ℝ) ≤ max K 1 * q := by positivity
    rw [hA]; linarith
  set P : ℂ → ℂ := fun s ↦ LFunction χ1 s * (LFunction χ2 s * LFunction χ3 s) with hP
  have hPd : Differentiable ℂ P :=
    (differentiable_LFunction hχ1).mul
      ((differentiable_LFunction hχ2).mul (differentiable_LFunction hχ3))
  have hprod : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖s‖ ≤ 7 / 2 → ‖P s‖ ≤ A ^ 3 * Q ^ 2 := by
    intro s hs hs2
    rw [hP]; simp only
    rw [norm_mul, norm_mul]
    have b1 := hbd q1 χ1 hχ1 s hs hs2
    have b2 := hbd q2 χ2 hχ2 s hs hs2
    have b3 := hbd q3 χ3 hχ3 s hs hs2
    have b3' : ‖LFunction χ3 s‖ ≤ A * Q := b3.trans (mul_le_mul_of_nonneg_left hq3 (by linarith))
    calc ‖LFunction χ1 s‖ * (‖LFunction χ2 s‖ * ‖LFunction χ3 s‖)
        ≤ A * q1 * (A * q2 * (A * Q)) := by gcongr
      _ = A ^ 3 * Q ^ 2 := by rw [hQ]; ring
  have hP1 : P 1 = ((l1 * (l2 * l3) : ℝ) : ℂ) := by
    rw [hP]; simp only; rw [hL1, hL2, hL3]; push_cast; ring
  have hlam0 : 0 ≤ l1 * (l2 * l3) := by positivity
  have hlamB : l1 * (l2 * l3) ≤ A ^ 3 * Q ^ 2 := by
    have := hprod 1 (by norm_num) (by norm_num)
    rwa [hP1, hnorm (by positivity)] at this
  have hB1 : 1 ≤ A ^ 3 * Q ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1) (one_le_pow₀ hQ1)
  have hneg : (riemannZeta β * P β).re ≤ 0 := by
    rw [hP]; simp only; rw [hzero]; simp
  have h := h0 (fourCoeff χ1 χ2 χ3) (fourCoeff_nonneg hχ1sq hχ2sq h3)
    (isMultiplicative_fourCoeff χ1 χ2 χ3).map_one
    (fun s hs ↦ LSeriesSummable_fourCoeff χ1 χ2 χ3 hs) P hPd
    (fun s hs ↦ LSeries_fourCoeff χ1 χ2 χ3 hs) (l1 * (l2 * l3)) (A ^ 3 * Q ^ 2) hlam0 hP1 hB1
    hlamB (fun s hs ↦ hprod s (sphere_re_norm hs).1 (sphere_re_norm hs).2) β hβ hβ1 hneg
  have hQ0 : 0 ≤ Q := by linarith
  have hpow : (A ^ 3 * Q ^ 2) ^ (8 * (1 - β)) ≤ A ^ 3 * Q ^ (16 * (1 - β)) := by
    refine (mul_rpow_le (one_le_pow₀ hA1) (by positivity) (by linarith)).trans_eq ?_
    rw [← Real.rpow_natCast Q 2, ← Real.rpow_mul hQ0]
    congr 2; push_cast; ring
  rw [hL1, hL2, hL3, hnorm hl1, hnorm hl2, hnorm hl3]
  calc 1 - β ≤ C0 * (A ^ 3 * Q ^ 2) ^ (8 * (1 - β)) * (l1 * (l2 * l3)) := h
    _ ≤ C0 * (A ^ 3 * Q ^ (16 * (1 - β))) * (l1 * (l2 * l3)) := by gcongr
    _ = C0 * A ^ 3 * Q ^ (16 * (1 - β)) * (l1 * l2 * l3) := by ring

/-! ### The product character -/

/-- The character `χ₁ χ₂` modulo `q₁ q₂`. -/
noncomputable def charProd {q1 q2 : ℕ} (χ1 : DirichletCharacter ℂ q1)
    (χ2 : DirichletCharacter ℂ q2) : DirichletCharacter ℂ (q1 * q2) :=
  changeLevel (Dvd.intro q2 rfl) χ1 * changeLevel (Dvd.intro_left q1 rfl) χ2

theorem charProd_apply {q1 q2 : ℕ} (χ1 : DirichletCharacter ℂ q1) (χ2 : DirichletCharacter ℂ q2)
    (n : ℕ) : charProd χ1 χ2 n = χ1 n * χ2 n := by
  by_cases hn : n.Coprime (q1 * q2)
  · have hc : IsCoprime (n : ℤ) ((q1 * q2 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hn
    have h1 := changeLevel_eq_cast_of_dvd' χ1 (Dvd.intro q2 rfl) hc
    have h2 := changeLevel_eq_cast_of_dvd' χ2 (Dvd.intro_left q1 rfl) hc
    simp only [Int.cast_natCast] at h1 h2
    rw [charProd, MulChar.mul_apply, h1, h2]
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    have : ¬ n.Coprime q1 ∨ ¬ n.Coprime q2 := by
      by_contra h
      push Not at h
      exact hn (Nat.Coprime.mul_right h.1 h.2)
    rcases this with h | h
    · rw [MulChar.map_nonunit χ1 (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
    · rw [MulChar.map_nonunit χ2 (by rwa [ZMod.isUnit_iff_coprime]), mul_zero]

theorem charProd_sq {q1 q2 : ℕ} {χ1 : DirichletCharacter ℂ q1} {χ2 : DirichletCharacter ℂ q2}
    (hχ1 : χ1 ^ 2 = 1) (hχ2 : χ2 ^ 2 = 1) : charProd χ1 χ2 ^ 2 = 1 := by
  rw [charProd, mul_pow, ← map_pow, ← map_pow, hχ1, hχ2, map_one, map_one, one_mul]

/-- If `χ₁ χ₂` is principal, then `χ₁` and `χ₂` have the same zeros in `(0, 1)`. -/
theorem LFunction_eq_zero_of_charProd_eq_one {q1 q2 : ℕ} [NeZero q1] [NeZero q2]
    {χ1 : DirichletCharacter ℂ q1} {χ2 : DirichletCharacter ℂ q2} (hχ1 : χ1 ≠ 1)
    (hχ1sq : χ1 ^ 2 = 1) (hχ2 : χ2 ≠ 1) (h : charProd χ1 χ2 = 1) {β : ℝ} (hβ : 0 < β)
    (hz : LFunction χ1 β = 0) : LFunction χ2 β = 0 := by
  set ψ1 := changeLevel (Dvd.intro q2 rfl : q1 ∣ q1 * q2) χ1 with hψ1
  set ψ2 := changeLevel (Dvd.intro_left q1 rfl : q2 ∣ q1 * q2) χ2 with hψ2
  have h1 : ψ1 * ψ2 = 1 := h
  have h2 : ψ1 * ψ1 = 1 := by rw [← pow_two, hψ1, ← map_pow, hχ1sq, map_one]
  have hψ : ψ2 = ψ1 := by
    calc ψ2 = (ψ1 * ψ1) * ψ2 := by rw [h2, one_mul]
      _ = ψ1 * (ψ1 * ψ2) := by rw [mul_assoc]
      _ = ψ1 := by rw [h1, mul_one]
  have e1 := LFunction_changeLevel (Dvd.intro q2 rfl : q1 ∣ q1 * q2) χ1 (s := (β : ℂ))
    (Or.inl hχ1)
  have e2 := LFunction_changeLevel (Dvd.intro_left q1 rfl : q2 ∣ q1 * q2) χ2 (s := (β : ℂ))
    (Or.inl hχ2)
  rw [hz, zero_mul] at e1
  rw [← hψ2, hψ, e1] at e2
  rcases mul_eq_zero.mp e2.symm with h | h
  · exact h
  · exfalso
    obtain ⟨p, hp, hp0⟩ := Finset.prod_eq_zero_iff.mp h
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h1 : χ2 p * (p : ℂ) ^ (-(β : ℂ)) = 1 := by
      rw [sub_eq_zero] at hp0; exact hp0.symm
    have hp0' : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlt : (p : ℝ) ^ (-β) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpp.one_lt) (by linarith)
    have hn : ‖χ2 p * (p : ℂ) ^ (-(β : ℂ))‖ < 1 := by
      rw [norm_mul, ← Complex.ofReal_natCast p,
        Complex.norm_cpow_eq_rpow_re_of_pos hp0']
      simp only [Complex.neg_re, Complex.ofReal_re]
      calc ‖χ2 p‖ * (p : ℝ) ^ (-β) ≤ 1 * (p : ℝ) ^ (-β) :=
            mul_le_mul_of_nonneg_right (χ2.norm_le_one _) (Real.rpow_nonneg hp0'.le _)
        _ < 1 := by linarith
    rw [h1, norm_one] at hn
    exact lt_irrefl _ hn

/-! ### Siegel's theorem -/

/-- **Siegel's theorem.** -/
theorem siegel : SiegelStatement := by
  intro ε hε
  obtain ⟨C2, hC2, h2⟩ := exists_two_bound
  obtain ⟨C4, hC4, h4⟩ := exists_four_bound
  obtain ⟨C9, hC9, h9⟩ := exists_norm_LFunction_one_le
  set d : ℝ := min (1 / 8) (ε / 32) with hd
  have hd0 : 0 < d := lt_min (by norm_num) (by linarith)
  have hd8 : d ≤ 1 / 8 := min_le_left _ _
  have hdε : 32 * d ≤ ε := by have := min_le_right (1 / 8 : ℝ) (ε / 32); linarith
  obtain ⟨β, hβd, hβ1, hζ⟩ := exists_re_riemannZeta_neg hd0
  have key2 : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
      ∀ β' : ℝ, β ≤ β' → β' < 1 → (riemannZeta β' * LFunction χ β').re ≤ 0 →
      (1 - β') / C2 * (q : ℝ) ^ (-ε) ≤ ‖LFunction χ 1‖ := by
    intro q _ χ hχ hχ2 β' hβ' hβ'1 hneg
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
    have hq0 : (0 : ℝ) < q := by linarith
    have h := h2 q χ hχ hχ2 β' (by linarith) hβ'1 hneg
    have hpow : (q : ℝ) ^ (8 * (1 - β')) ≤ (q : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    have hqε : 0 < (q : ℝ) ^ ε := Real.rpow_pos_of_pos hq0 _
    have e : (1 - β') / C2 * (q : ℝ) ^ (-ε) = (1 - β') / (C2 * (q : ℝ) ^ ε) := by
      rw [Real.rpow_neg hq0.le]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have hn := norm_nonneg (LFunction χ 1)
    calc 1 - β' ≤ C2 * (q : ℝ) ^ (8 * (1 - β')) * ‖LFunction χ 1‖ := h
      _ ≤ C2 * (q : ℝ) ^ ε * ‖LFunction χ 1‖ := by gcongr
      _ = ‖LFunction χ 1‖ * (C2 * (q : ℝ) ^ ε) := by ring
  by_cases hB : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
      (riemannZeta β * LFunction χ β).re ≤ 0
  · exact ⟨(1 - β) / C2, div_pos (by linarith) hC2, fun q _ χ hχ hχ2 ↦
      key2 q χ hχ hχ2 β le_rfl hβ1 (hB q χ hχ hχ2)⟩
  · push Not at hB
    obtain ⟨q1, hq1inst, χ1, hχ1, hχ1sq, hpos⟩ := hB
    obtain ⟨l1, hl1, hL1⟩ := LFunction_one_pos hχ1 hχ1sq
    have hβ0 : 0 < β := by linarith
    have him := LFunction_ofReal_im hχ1 hχ1sq hβ0
    have hreneg : (LFunction χ1 β).re < 0 := by
      rw [Complex.mul_re, him, mul_zero, sub_zero] at hpos
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith
    obtain ⟨β1, hββ1, hβ11, hzero⟩ := exists_zero_of_re_neg hχ1 hχ1sq hβ0 hreneg
    have hd1 : 0 < 1 - β1 := by linarith
    obtain ⟨Kp, hKp, hpoly⟩ := exists_polylog_le_rpow (B := 2)
      (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < ε / 2)
    have hq1 : (1 : ℝ) ≤ q1 := by exact_mod_cast (NeZero.one_le : 1 ≤ q1)
    have hq1ε : 0 < (q1 : ℝ) ^ ε := Real.rpow_pos_of_pos (by linarith) _
    have hC90 : 0 < C9 := by linarith
    refine ⟨min ((1 - β1) / (C4 * l1 * C9 * Kp * (q1 : ℝ) ^ ε)) ((1 - β1) / C2),
      lt_min (div_pos hd1 (by positivity)) (div_pos hd1 hC2), fun q _ χ hχ hχ2 ↦ ?_⟩
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
    have hq0 : (0 : ℝ) < q := by linarith
    have hqε : 0 < (q : ℝ) ^ (-ε) := Real.rpow_pos_of_pos hq0 _
    by_cases h12 : charProd χ1 χ = 1
    · have hz2 := LFunction_eq_zero_of_charProd_eq_one hχ1 hχ1sq hχ h12
        (by linarith : 0 < β1) hzero
      have := key2 q χ hχ hχ2 β1 hββ1.le hβ11 (by rw [hz2, mul_zero]; simp)
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hqε.le).trans this
    · have hχ3sq := charProd_sq hχ1sq hχ2
      have h := h4 q1 χ1 q χ (q1 * q) (charProd χ1 χ) hχ1 hχ1sq hχ hχ2 h12 hχ3sq
        (charProd_apply χ1 χ) (by push_cast; exact le_rfl) β1 (by linarith) hβ11 hzero
      have hn1 : ‖LFunction χ1 1‖ = l1 := by
        rw [hL1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl1]
      have hn3 := h9 (q1 * q) (charProd χ1 χ) h12
      rw [Nat.cast_mul] at hn3
      set Q : ℝ := (q1 : ℝ) * q with hQ
      have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hq1 hq
      have hQ0 : 0 < Q := by linarith
      have hlogQ : (1 + Real.log Q) ^ 2 ≤ Kp * Q ^ (ε / 2) := by
        have h1 := hpoly Q hQ1
        have h2 : (2 + Real.log Q) ^ (2 : ℝ) = (2 + Real.log Q) ^ 2 := by
          rw [← Real.rpow_natCast]; norm_num
        rw [h2] at h1
        have h3 := Real.log_nonneg hQ1
        exact (pow_le_pow_left₀ (by linarith) (by linarith) 2).trans h1
      have hQpow : Q ^ (16 * (1 - β1)) ≤ Q ^ (ε / 2) :=
        Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      have hn3' : ‖LFunction (charProd χ1 χ) 1‖ ≤ C9 * (Kp * Q ^ (ε / 2)) :=
        hn3.trans (mul_le_mul_of_nonneg_left hlogQ hC90.le)
      have hLχ0 := norm_nonneg (LFunction χ 1)
      have hl10 := hl1.le
      have hQε : 0 ≤ Q ^ (ε / 2) := Real.rpow_nonneg hQ0.le _
      have hstep : 1 - β1 ≤ ‖LFunction χ 1‖ * (C4 * l1 * C9 * Kp * (q1 : ℝ) ^ ε * (q : ℝ) ^ ε) := by
        calc 1 - β1 ≤ C4 * Q ^ (16 * (1 - β1))
              * (‖LFunction χ1 1‖ * ‖LFunction χ 1‖ * ‖LFunction (charProd χ1 χ) 1‖) := h
          _ ≤ C4 * Q ^ (ε / 2) * (l1 * ‖LFunction χ 1‖ * (C9 * (Kp * Q ^ (ε / 2)))) := by
              rw [hn1]; gcongr
          _ = ‖LFunction χ 1‖ * (C4 * l1 * C9 * Kp * (Q ^ (ε / 2) * Q ^ (ε / 2))) := by ring
          _ = ‖LFunction χ 1‖ * (C4 * l1 * C9 * Kp * ((q1 : ℝ) ^ ε * (q : ℝ) ^ ε)) := by
              rw [← Real.rpow_add hQ0, add_halves, hQ, Real.mul_rpow (by linarith) hq0.le]
          _ = ‖LFunction χ 1‖ * (C4 * l1 * C9 * Kp * (q1 : ℝ) ^ ε * (q : ℝ) ^ ε) := by ring
      have hqεpos : 0 < (q : ℝ) ^ ε := Real.rpow_pos_of_pos hq0 _
      have e : (1 - β1) / (C4 * l1 * C9 * Kp * (q1 : ℝ) ^ ε) * (q : ℝ) ^ (-ε)
          = (1 - β1) / (C4 * l1 * C9 * Kp * (q1 : ℝ) ^ ε * (q : ℝ) ^ ε) := by
        rw [Real.rpow_neg hq0.le]; field_simp
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hqε.le).trans ?_
      rw [e, div_le_iff₀ (by positivity)]
      exact hstep

/-! ### Unconditional consequences -/

/-- **The Siegel–Walfisz theorem.** -/
theorem siegelWalfisz : SiegelWalfiszStatement := siegelWalfisz_of_siegel siegel

/-- **The Bombieri–Vinogradov theorem** (ψ form). -/
theorem bombieriVinogradovPsi : BombieriVinogradovStatementPsi :=
  bombieriVinogradov_of_siegel siegel

/-- **The Bombieri–Vinogradov theorem** (π form): `EH(θ)` holds for every `θ < 1/2`. -/
theorem bombieriVinogradov : BombieriVinogradovStatement := bombieriVinogradovPi_of_siegel siegel

end ElliottHalberstam
