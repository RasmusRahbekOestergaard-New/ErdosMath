import ElliottHalberstam.SiegelApplication

/-!
# Real characters on the real axis

For a real non-principal character `χ`:

* `L(σ, χ)` is real for real `σ > 0` (`LFunction_ofReal_im`);
* `L(2, χ) > 0` (`LFunction_two_re_pos`);
* if `L(β, χ) < 0` for some `β > 0`, then `L(β₁, χ) = 0` for some `β < β₁ < 1`
  (`exists_zero_of_re_neg`);
* `L(1, χ) > 0` (`LFunction_one_pos`).

Also `Re ζ(β) < 0` for some `β < 1` arbitrarily close to `1` (`exists_re_riemannZeta_neg`).
-/

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem char_im_eq_zero {χ : DirichletCharacter ℂ q} (hχ2 : χ ^ 2 = 1) (a : ZMod q) :
    (χ a).im = 0 := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ2 a with h | h | h <;> simp [h]

/-- `L(σ, χ)` is real for real `χ ≠ 1` and real `σ > 0`. -/
theorem LFunction_ofReal_im {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
    {σ : ℝ} (hσ : 0 < σ) : (LFunction χ σ).im = 0 := by
  have h := LFunction_eq_stripSeries (fun i ↦ χ i) (MulChar.sum_eq_zero_of_ne_one hχ)
    (fun i ↦ χ.norm_le_one i) (s := (σ : ℂ)) (by simpa using hσ)
  rw [show LFunction χ σ = ZMod.LFunction (fun i ↦ χ i) σ from rfl, h, stripSeries]
  have hterm : ∀ n : ℕ, periodicSum (fun i ↦ χ i) (n + 1) * cpowDiff (n + 1) (σ : ℂ)
      = (((periodicSum (fun i ↦ χ i) (n + 1) * cpowDiff (n + 1) (σ : ℂ)).re : ℝ) : ℂ) := by
    intro n
    refine Complex.ext (by simp) ?_
    have hp : (periodicSum (fun i ↦ χ i) (n + 1)).im = 0 := by
      rw [periodicSum, Complex.im_sum]
      exact Finset.sum_eq_zero fun m _ ↦ char_im_eq_zero hχ2 _
    have hc : ∀ m : ℕ, (((m : ℂ)) ^ (-(σ : ℂ))).im = 0 := by
      intro m
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow (Nat.cast_nonneg m)]
      exact Complex.ofReal_im _
    have hd : (cpowDiff (n + 1) (σ : ℂ)).im = 0 := by
      rw [cpowDiff, Complex.sub_im, hc, hc, sub_zero]
    rw [Complex.mul_im, hp, hd]; simp
  rw [tsum_congr hterm, ← Complex.ofReal_tsum]
  exact Complex.ofReal_im _

/-- `∑ a(n) n^{-2}` has real part at least `1` if `a ≥ 0` and `a(1) = 1`. -/
theorem one_le_re_LSeries_two (a : ArithmeticFunction ℂ) (ha : ∀ n, 0 ≤ a n) (ha1 : a 1 = 1)
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable ↗a s) : 1 ≤ (LSeries ↗a 2).re := by
  set a' : ℕ → ℝ := fun n ↦ (a n).re with ha'
  have hcoe : (fun n ↦ ((a' n : ℝ) : ℂ)) = ↗a := by
    funext n
    refine Complex.ext (by simp [ha']) ?_
    have := (Complex.nonneg_iff.mp (ha n)).2
    simp [ha', ← this]
  have ha'0 : ∀ n, 0 ≤ a' n := fun n ↦ (Complex.nonneg_iff.mp (ha n)).1
  have habs : LSeries.abscissaOfAbsConv (fun n ↦ ((a' n : ℝ) : ℂ)) ≤ 1 := by
    rw [hcoe]
    exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y hy ↦
      hsum y (by simpa using (by exact_mod_cast hy : (1 : ℝ) < y))
  have h := (re_LSeries_logMul_two ha'0 habs 0).2 rfl
  rw [Function.iterate_zero, id, hcoe] at h
  have h1 : a' 1 = 1 := by rw [ha']; simp [ha1]
  linarith

/-- `L(2, χ) > 0` for a real character `χ ≠ 1`. -/
theorem LFunction_two_re_pos {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) :
    0 < (LFunction χ 2).re := by
  have h2 : (1 : ℝ) < ((2 : ℂ)).re := by simp
  have h1 := one_le_re_LSeries_two (zetaMul χ) (zetaMul_nonneg hχ2)
    (isMultiplicative_zetaMul χ).map_one (fun s hs ↦ LSeriesSummable_zetaMul χ hs)
  rw [LSeries_zetaMul χ h2, Complex.mul_re] at h1
  have hz := riemannZeta_pos_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  rw [Complex.pos_iff] at hz
  have hz1 : 0 < (riemannZeta 2).re := by simpa using hz.1
  have hz2 : (riemannZeta 2).im = 0 := by simpa using hz.2.symm
  rw [hz2, zero_mul, sub_zero] at h1
  by_contra hneg
  rw [not_lt] at hneg
  nlinarith

/-- **A negative value forces a real zero.** -/
theorem exists_zero_of_re_neg {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
    {β : ℝ} (hβ : 0 < β) (hneg : (LFunction χ β).re < 0) :
    ∃ β₁ : ℝ, β < β₁ ∧ β₁ < 1 ∧ LFunction χ β₁ = 0 := by
  set ℓ : ℝ → ℝ := fun σ ↦ (LFunction χ σ).re with hℓ
  have hcont : Continuous ℓ :=
    Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  have h2 : 0 < ℓ 2 := by
    have := LFunction_two_re_pos hχ hχ2
    simpa [hℓ] using this
  have hmem : (0 : ℝ) ∈ Set.uIcc (ℓ β) (ℓ 2) := by
    rw [Set.mem_uIcc]; left; exact ⟨hneg.le, h2.le⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc hcont.continuousOn hmem
  rw [Set.mem_uIcc] at hc
  have hcpos : 0 < c := by rcases hc with h | h <;> linarith [h.1]
  have hzero : LFunction χ c = 0 :=
    Complex.ext (by simpa [hℓ] using hc0) (by simpa using LFunction_ofReal_im hχ hχ2 hcpos)
  have hc1 : c < 1 := by
    by_contra h
    rw [not_lt] at h
    exact LFunction_ne_zero_of_one_le_re χ (s := (c : ℂ)) (Or.inl hχ) (by simpa using h) hzero
  have hβc : β ≤ c := by rcases hc with h | h <;> linarith [h.1]
  have hne : β ≠ c := by
    intro h
    rw [← h] at hc0
    exact hneg.ne hc0
  exact ⟨c, lt_of_le_of_ne hβc hne, hc1, hzero⟩

/-- `L(1, χ) > 0` for a real character `χ ≠ 1`. -/
theorem LFunction_one_pos {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) :
    ∃ l > (0 : ℝ), LFunction χ 1 = (l : ℂ) := by
  have him : (LFunction χ 1).im = 0 := by
    have := LFunction_ofReal_im hχ hχ2 (σ := 1) one_pos
    simpa using this
  have heq : LFunction χ 1 = (((LFunction χ 1).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [him])
  refine ⟨(LFunction χ 1).re, ?_, heq⟩
  have hne : (LFunction χ 1).re ≠ 0 := by
    intro h
    exact LFunction_apply_one_ne_zero hχ (by rw [heq, h]; simp)
  by_contra hneg
  rw [not_lt] at hneg
  have hlt : (LFunction χ ((1 : ℝ) : ℂ)).re < 0 := by
    simpa using lt_of_le_of_ne hneg hne
  obtain ⟨β₁, h1, h2, -⟩ := exists_zero_of_re_neg hχ hχ2 one_pos hlt
  linarith

/-- `|L(1, χ)| ≤ C (1 + log q)²` for `χ ≠ 1`. -/
theorem exists_norm_LFunction_one_le :
    ∃ C ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ‖LFunction χ 1‖ ≤ C * (1 + Real.log q) ^ 2 := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_LSeries_char_le₀
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_LFunction_one_sub_le
  refine ⟨2 * C₀ + C₁, by linarith, fun q _ χ hχ ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hlogq := Real.log_nonneg hq1
  have ha := h₀ q χ hχ 2 (by simp)
  have hb := h₁ q χ hχ 2 (by simp) (by simp) (by simp)
  have hn : ‖(2 : ℂ) - 1‖ = 1 := by norm_num
  have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [hn, mul_one] at hb
  rw [hn2] at ha
  have hlog2 : Real.log (q * 2) ≤ 1 + Real.log q := by
    rw [Real.log_mul (by linarith) (by norm_num)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hsq : 1 + Real.log q ≤ (1 + Real.log q) ^ 2 := by nlinarith
  have h3 : ‖LFunction χ 1‖ ≤ ‖LSeries (fun n : ℕ ↦ χ n) 2‖
      + ‖LSeries (fun n : ℕ ↦ χ n) 2 - LFunction χ 1‖ := by
    have := norm_sub_le (LSeries (fun n : ℕ ↦ χ n) 2)
      (LSeries (fun n : ℕ ↦ χ n) 2 - LFunction χ 1)
    simpa using this
  have h4 : C₀ * (1 + Real.log (q * 2)) ≤ 2 * C₀ * (1 + Real.log q) ^ 2 := by
    have : 1 + Real.log (q * 2) ≤ 2 * (1 + Real.log q) ^ 2 := by linarith
    calc C₀ * (1 + Real.log (q * 2)) ≤ C₀ * (2 * (1 + Real.log q) ^ 2) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = 2 * C₀ * (1 + Real.log q) ^ 2 := by ring
  calc ‖LFunction χ 1‖ ≤ 2 * C₀ * (1 + Real.log q) ^ 2 + C₁ * (1 + Real.log q) ^ 2 := by
        linarith
    _ = (2 * C₀ + C₁) * (1 + Real.log q) ^ 2 := by ring

/-- `Re ζ(β) < 0` for some real `β < 1` arbitrarily close to `1`. -/
theorem exists_re_riemannZeta_neg {d : ℝ} (hd : 0 < d) :
    ∃ β : ℝ, 1 - d < β ∧ β < 1 ∧ (riemannZeta β).re < 0 := by
  have hto : Tendsto (fun β : ℝ ↦ (β : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      have hβ' : β < 1 := hβ
      show (β : ℂ) ≠ 1
      intro h
      have : β = 1 := by exact_mod_cast h
      linarith
  have hre : Tendsto (fun β : ℝ ↦ (((β : ℂ) - 1) * riemannZeta β).re) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have := (Complex.continuous_re.tendsto (1 : ℂ)).comp (riemannZeta_residue_one.comp hto)
    rw [Complex.one_re] at this
    exact this
  have hev := hre.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hIoo : Set.Ioo (1 - d) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by linarith)
  obtain ⟨β, hβ, hβ2⟩ := (hev.and hIoo).exists
  refine ⟨β, hβ2.1, hβ2.2, ?_⟩
  have e : ((β : ℂ) - 1) * riemannZeta β = (((β - 1 : ℝ)) : ℂ) * riemannZeta β := by
    push_cast; ring
  rw [e, Complex.re_ofReal_mul] at hβ
  have hβ1 : β - 1 < 0 := by linarith [hβ2.2]
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith

end ElliottHalberstam
