/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SInftyCount
import Young.Hybrid.SInftyLine
import Young.Hybrid.MellinDecay
import Young.Hybrid.SmoothCount
import Young.Hybrid.Divisor

/-!
# The total shifted term `O₊'` (blueprint, Prop. 5.5 Step 9)

Summing the bound of `SInftyCount` over the gcd parameters `(g₁, g₂, e₁, e₂)` bounds `H_∞(y)`, and
the rapid decay of `Φ(y)` bounds `O₊' = (1/2π) ∫ Φ(y) H_∞(y) dy`.
-/

open Finset Complex MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

/-- `|Φ(y)| (1 + |y|)^n ≤ K` for every `n`. -/
theorem norm_phiLine_le_pow (w : YWeight) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (n : ℕ) :
    ∃ K, ∀ y : ℝ, ‖phiLine w ε y‖ * (1 + |y|) ^ n ≤ K := by
  obtain ⟨KM, hKM⟩ := norm_mellinW_le_pow w hε (n + 1)
  obtain ⟨C, hC⟩ := norm_eProd_le hε
  set Z := (1 - ε)⁻¹ + 1 + 1 / ε
  refine ⟨KM * Z * max C 0, fun y ↦ ?_⟩
  set s : ℂ := ε + y * I
  have hsre : s.re = ε := by simp [s]
  have hsim : s.im = y := by simp [s]
  have hM := hKM s (by rw [hsre]) (by rw [hsre]; linarith)
  rw [hsim] at hM
  have hE : ‖eProd s‖ ≤ max C 0 := (hC s (by rw [hsre])).trans (le_max_left _ _)
  have hζ : ‖riemannZeta s‖ ≤ Z * (1 + |y|) := by
    have h := norm_riemannZeta_le hε (s := s) (by rw [hsre]) (line_ne_one hε1 y)
    have h1 : 1 - ε ≤ ‖s - 1‖ := by
      have := abs_re_le_norm (s - 1)
      rw [sub_re, hsre, one_re, abs_of_neg (by linarith)] at this
      linarith
    have h2 : ‖s - 1‖⁻¹ ≤ (1 - ε)⁻¹ := inv_anti₀ (by linarith) h1
    have h3 : ‖s‖ ≤ 1 + |y| := by
      have := Complex.norm_le_abs_re_add_abs_im s
      rw [hsre, hsim, abs_of_pos hε] at this; linarith
    have hy : 0 ≤ |y| := abs_nonneg y
    have hZ1 : 0 ≤ (1 - ε)⁻¹ := inv_nonneg.2 (by linarith)
    calc ‖riemannZeta s‖ ≤ ‖s - 1‖⁻¹ + 1 + ‖s‖ / ε := h
      _ ≤ (1 - ε)⁻¹ + 1 + (1 + |y|) / ε := by gcongr
      _ ≤ Z * (1 + |y|) := by
          simp only [Z]
          rw [add_mul, add_mul, div_eq_mul_inv, one_div]
          nlinarith [mul_nonneg hZ1 hy, inv_nonneg.2 hε.le]
  have hKM0 : 0 ≤ KM := le_trans (by positivity) hM
  calc ‖phiLine w ε y‖ * (1 + |y|) ^ n
      = ‖mellinW w s‖ * ‖riemannZeta s‖ * ‖eProd s‖ * (1 + |y|) ^ n := by
        simp only [phiLine, norm_mul, s]
    _ ≤ ‖mellinW w s‖ * (Z * (1 + |y|)) * max C 0 * (1 + |y|) ^ n := by gcongr
    _ = (‖mellinW w s‖ * (1 + |y|) ^ (n + 1)) * Z * max C 0 := by ring
    _ ≤ KM * Z * max C 0 := by gcongr

/-- `∫ |Φ(y)| (1 + |ε + iy|)^4 dy < ∞`. -/
theorem integrable_phiLine_weight (w : YWeight) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Integrable fun y : ℝ ↦ ‖phiLine w ε y‖ * (1 + ‖(ε : ℂ) + y * I‖) ^ 4 := by
  obtain ⟨K, hK⟩ := norm_phiLine_le_pow w hε hε1 6
  have hc : Continuous fun y : ℝ ↦ ((‖phiLine w ε y‖ * (1 + ‖(ε : ℂ) + y * I‖) ^ 4 : ℝ) : ℂ) := by
    refine Complex.continuous_ofReal.comp ?_
    exact (continuous_phiLine w hε hε1).norm.mul ((continuous_const.add (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).norm).pow 4)
  have h := integrable_of_decay hc (K := 16 * K) (p := 2) le_rfl fun y ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hs : 1 + ‖(ε : ℂ) + y * I‖ ≤ 2 * (1 + |y|) := by
      have := Complex.norm_le_abs_re_add_abs_im ((ε : ℂ) + y * I)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at this
      rw [abs_of_pos hε] at this
      linarith [abs_nonneg y]
    have h1 : (1 + ‖(ε : ℂ) + y * I‖) ^ 4 ≤ 16 * (1 + |y|) ^ 4 := by
      calc (1 + ‖(ε : ℂ) + y * I‖) ^ 4 ≤ (2 * (1 + |y|)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hs 4
        _ = 16 * (1 + |y|) ^ 4 := by ring
    have h2 := hK y
    calc ‖phiLine w ε y‖ * (1 + ‖(ε : ℂ) + y * I‖) ^ 4 * (1 + |y|) ^ 2
        ≤ ‖phiLine w ε y‖ * (16 * (1 + |y|) ^ 4) * (1 + |y|) ^ 2 := by gcongr
      _ = 16 * (‖phiLine w ε y‖ * (1 + |y|) ^ 6) := by ring
      _ ≤ 16 * K := by gcongr
  have := h.norm
  refine this.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (by positivity)

theorem boxSupp_redCoeff {N : ℝ} {α : ℕ × ℕ → ℂ} {N₁ N₂ : ℝ} (hα : BoxSupp α N₁ N₂)
    {g₁ g₂ : ℕ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) (e₁ e₂ : ℕ) :
    BoxSupp (redCoeff N α g₁ g₂ e₁ e₂) (N₁ / g₁) (N₂ / g₂) := by
  intro u hu
  unfold redCoeff at hu
  split_ifs at hu with h
  swap
  · exact absurd rfl hu
  obtain ⟨a1, a2, b1, b2⟩ := hα _ hu
  simp only [liftPair] at a1 a2 b1 b2
  push_cast at a1 a2 b1 b2
  have hg₁' : (0 : ℝ) < g₁ := by positivity
  have hg₂' : (0 : ℝ) < g₂ := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hg₁']; linarith
  · rw [mul_div_assoc', lt_div_iff₀ hg₁']; linarith
  · rw [div_le_iff₀ hg₂']; linarith
  · rw [mul_div_assoc', lt_div_iff₀ hg₂']; linarith

open scoped Classical in
theorem sum_norm_redCoeff_sq {N : ℝ} (α : ℕ × ℕ → ℂ) {g₁ g₂ : ℕ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (e₁ e₂ : ℕ) :
    ∑ u ∈ pairs (N / (g₁ * g₂)), ‖redCoeff N α g₁ g₂ e₁ e₂ u‖ ^ 2 =
      ∑ x ∈ pairs N, if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then ‖α x‖ ^ 2 else 0 := by
  have h := sum_pairs_div_eq (N := N) (e₁ := e₁) (e₂ := e₂) hg₁ hg₂ (fun x ↦ ((‖α x‖ ^ 2 : ℝ) : ℂ))
  have e1 : ∀ u, ‖redCoeff N α g₁ g₂ e₁ e₂ u‖ ^ 2 =
      if e₁ ∣ u.1 ∧ e₂ ∣ u.2 ∧ liftPair g₁ g₂ u ∈ pairs N then ‖α (liftPair g₁ g₂ u)‖ ^ 2 else 0 := by
    intro u; unfold redCoeff; split_ifs <;> simp
  simp_rw [e1]
  have h2 : (((∑ u ∈ pairs (N / (g₁ * g₂)), if e₁ ∣ u.1 ∧ e₂ ∣ u.2 ∧ liftPair g₁ g₂ u ∈ pairs N then
      ‖α (liftPair g₁ g₂ u)‖ ^ 2 else 0 : ℝ)) : ℂ) =
      (((∑ x ∈ pairs N, if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then ‖α x‖ ^ 2 else 0 : ℝ)) : ℂ) := by
    simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero]
    exact h.symm
  exact_mod_cast h2


theorem sum_Icc_dvd_le (M a : ℕ) (ha : a ≠ 0) :
    (∑ n ∈ Icc 1 M, if n ∣ a then (1 : ℝ) else 0) ≤ #a.divisors := by
  classical
  rw [Finset.sum_boole]
  exact_mod_cast card_le_card fun n hn ↦ by
    rw [mem_filter] at hn; exact Nat.mem_divisors.2 ⟨hn.2, ha⟩

open scoped Classical in
/-- **Multiplicity of the gcd parameters**: `Σ_{g, e} ‖A^{g,e}‖² ≪ N^ε ‖α‖²`. -/
theorem sum_gcd_mult_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℝ) (α : ℕ × ℕ → ℂ), 0 ≤ N →
      ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
        ∑ x ∈ pairs N, (if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then ‖α x‖ ^ 2 else 0) ≤
        C * N ^ ε * ∑ x ∈ pairs N, ‖α x‖ ^ 2 := by
  obtain ⟨Cd, hCd, hd⟩ := card_divisors_le_rpow (ε := ε / 2) (by positivity)
  refine ⟨Cd ^ 4, one_le_pow₀ hCd, fun N α hN ↦ ?_⟩
  set M := ⌊N⌋₊
  -- bring `x` outside
  have hswap : ∑ g₁ ∈ Icc 1 M, ∑ g₂ ∈ Icc 1 M, ∑ e₁ ∈ Icc 1 M, ∑ e₂ ∈ Icc 1 M,
      ∑ x ∈ pairs N, (if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then ‖α x‖ ^ 2 else 0) =
      ∑ x ∈ pairs N, ‖α x‖ ^ 2 * ∑ g₁ ∈ Icc 1 M, ∑ g₂ ∈ Icc 1 M, ∑ e₁ ∈ Icc 1 M, ∑ e₂ ∈ Icc 1 M,
        (if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then (1 : ℝ) else 0) := by
    symm
    simp_rw [mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm (s := pairs N)]; refine sum_congr rfl fun g₁ _ ↦ ?_
    rw [Finset.sum_comm (s := pairs N)]; refine sum_congr rfl fun g₂ _ ↦ ?_
    rw [Finset.sum_comm (s := pairs N)]; refine sum_congr rfl fun e₁ _ ↦ ?_
    rw [Finset.sum_comm (s := pairs N)]
  rw [hswap, mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨h1, h2, h12⟩ := mem_pairs hx
  have ha : x.1 ≠ 0 := by omega
  have hb : x.2 ≠ 0 := by omega
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  set fa : ℕ → ℝ := fun n ↦ if n ∣ x.1 then 1 else 0
  set fb : ℕ → ℝ := fun n ↦ if n ∣ x.2 then 1 else 0
  have hpt : ∀ g₁ g₂ e₁ e₂ : ℕ, (if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then (1 : ℝ) else 0) ≤
      fa g₁ * fb g₂ * (fa e₁ * fb e₂) := by
    intro g₁ g₂ e₁ e₂
    split_ifs with h
    · have : g₁ ∣ x.1 := (Dvd.intro e₁ rfl).trans h.1
      have : e₁ ∣ x.1 := (Dvd.intro_left g₁ rfl).trans h.1
      have : g₂ ∣ x.2 := (Dvd.intro e₂ rfl).trans h.2
      have : e₂ ∣ x.2 := (Dvd.intro_left g₂ rfl).trans h.2
      simp [fa, fb, *]
    · simp only [fa, fb]; split_ifs <;> norm_num
  have hA := sum_Icc_dvd_le M x.1 ha
  have hB := sum_Icc_dvd_le M x.2 hb
  have hfa : 0 ≤ ∑ n ∈ Icc 1 M, fa n := sum_nonneg fun n _ ↦ by simp only [fa]; split_ifs <;> norm_num
  have hfb : 0 ≤ ∑ n ∈ Icc 1 M, fb n := sum_nonneg fun n _ ↦ by simp only [fb]; split_ifs <;> norm_num
  calc ∑ g₁ ∈ Icc 1 M, ∑ g₂ ∈ Icc 1 M, ∑ e₁ ∈ Icc 1 M, ∑ e₂ ∈ Icc 1 M,
        (if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then (1 : ℝ) else 0)
      ≤ ∑ g₁ ∈ Icc 1 M, ∑ g₂ ∈ Icc 1 M, ∑ e₁ ∈ Icc 1 M, ∑ e₂ ∈ Icc 1 M,
        fa g₁ * fb g₂ * (fa e₁ * fb e₂) :=
        sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦
          hpt _ _ _ _
    _ = (∑ n ∈ Icc 1 M, fa n) ^ 2 * (∑ n ∈ Icc 1 M, fb n) ^ 2 := by
        simp_rw [← mul_sum, ← sum_mul]; rw [← sum_mul_sum]; ring
    _ ≤ (#x.1.divisors : ℝ) ^ 2 * (#x.2.divisors : ℝ) ^ 2 := by gcongr
    _ ≤ (Cd * (x.1 : ℝ) ^ (ε / 2)) ^ 2 * (Cd * (x.2 : ℝ) ^ (ε / 2)) ^ 2 := by
        gcongr
        · exact hd _ ha
        · exact hd _ hb
    _ = Cd ^ 4 * ((x.1 : ℝ) * x.2) ^ ε := by
        rw [Real.mul_rpow (by positivity) (by positivity), mul_pow, mul_pow,
          ← Real.rpow_natCast ((x.1 : ℝ) ^ (ε / 2)), ← Real.rpow_natCast ((x.2 : ℝ) ^ (ε / 2)),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
        push_cast; ring_nf
    _ ≤ Cd ^ 4 * N ^ ε := by gcongr


open scoped Classical in
theorem card_smooth_filter_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m B : ℕ), m ≠ 0 → 1 ≤ B →
      (#((Icc 1 B).filter fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ m) : ℝ) ≤
        C * (B : ℝ) ^ ε * (m : ℝ) ^ ε := by
  classical
  obtain ⟨C, hC, h⟩ := card_smooth_le_rpow hε
  refine ⟨C, hC, fun m B hm hB ↦ ?_⟩
  have := h m B hm (by exact_mod_cast hB)
  rw [Nat.floor_natCast] at this
  refine le_trans (le_of_eq ?_) this
  congr 2
  refine filter_congr fun r hr ↦ ?_
  have hr0 : r ≠ 0 := by have := (mem_Icc.1 hr).1; omega
  constructor
  · intro h p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, h p hp.1 hp.2.1, hm⟩
  · intro h p hp hpr
    exact (Nat.mem_primeFactors.1 (h (Nat.mem_primeFactors.2 ⟨hp, hpr, hr0⟩))).2.1

theorem card_pairs_le_sq {N : ℝ} (hN : 0 ≤ N) : (#(pairs N) : ℝ) ≤ N ^ 2 := by
  have h1 : #(pairs N) ≤ ⌊N⌋₊ * ⌊N⌋₊ := by
    unfold pairs
    refine (card_filter_le _ _).trans ?_
    rw [card_product, Nat.card_Icc]; simp
  have h2 : ((⌊N⌋₊ : ℕ) : ℝ) ≤ N := Nat.floor_le hN
  calc (#(pairs N) : ℝ) ≤ (⌊N⌋₊ * ⌊N⌋₊ : ℕ) := by exact_mod_cast h1
    _ = (⌊N⌋₊ : ℝ) * ⌊N⌋₊ := by push_cast; ring
    _ ≤ N * N := mul_le_mul h2 h2 (Nat.cast_nonneg _) hN
    _ = N ^ 2 := by ring

section total
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- **The bound for `H_∞(y)`**, for box-supported `α`, given `Δ'`-type bounds with constraint
`K_c`. -/
theorem exists_hTot_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (w : YWeight) (n : ℕ) :
    ∃ Cn Cf Kp Cd Cs Cm : ℝ, 0 ≤ Cn ∧ 0 ≤ Cf ∧ 0 < Kp ∧ 1 ≤ Cd ∧ 1 ≤ Cs ∧ 1 ≤ Cm ∧
    ∀ (T Bw : ℝ), 1 ≤ T → (∀ x, w.w x ≤ Bw) → ∀ (Q : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k →
    ∀ (α : ℕ × ℕ → ℂ) (N N₁ N₂ : ℝ) (B J : ℕ) (t : ℝ), 1 ≤ N → 0 < N₁ → 0 < N₂ →
    BoxSupp α N₁ N₂ → N ≤ 8 * (N₁ * N₂) → N₁ * N₂ ≤ N → 1 ≤ B →
    4 * 2 ^ (J + 1) / (k * Q) ≤ B →
    ∀ Lam Kc D₀ : ℝ, 0 < Lam → 0 ≤ D₀ →
    32768 * N ^ 2 * (1024 * T * Lam ^ 2 + 1400 * Lam) / (k * Q ^ 2) ≤ Kc →
    (∀ (X R U C : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ C → 1 ≤ ℓ →
      X * R ^ 2 * ℓ * U ≤ Kc → X ≤ C → YoungBound allΘ R ℓ U (N / C) (D₀ / X)) →
    ‖hTot w Q T N ε k B J α t‖ ≤
      (1 + ‖(ε : ℂ) + t * I‖) ^ 4 *
        (((Cd * ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) ^ ε) * (J + 2 : ℕ) *
            (Cs * (B : ℝ) ^ ε * ((k * (⌊N⌋₊ * ⌊N⌋₊) : ℕ) : ℝ) ^ ε) *
            (Nat.clog 2 (⌊N⌋₊ * ⌊N⌋₊) + 2 : ℕ)) *
          (Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) * ((((⌊N⌋₊ * ⌊N⌋₊) * k * B : ℕ) : ℝ)) ^ ε *
              ((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * ((k : ℝ) * N) ^ (3 * ε) * Bw *
              (Q ^ 2 * k * T * D₀ / N) +
            (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * N ^ 4)) *
              (Cf * T / T ^ n / Lam ^ n) * N ^ 2) * (Cm * N ^ ε)) *
        ∑ x ∈ pairs N, ‖α x‖ ^ 2 := by
  obtain ⟨Cn, Cf, Kp, hCn, hCf, hKp, hbil⟩ := exists_bilin_restInf_le hε hε1 w n
  obtain ⟨Cd, hCd, hd⟩ := card_divisors_le_rpow hε
  obtain ⟨Cs, hCs, hs⟩ := card_smooth_filter_le hε
  obtain ⟨Cm, hCm, hm⟩ := sum_gcd_mult_le hε
  refine ⟨Cn, Cf, Kp, Cd, Cs, Cm, hCn, hCf, hKp, hCd, hCs, hCm, ?_⟩
  intro T Bw hT hB Q k hQ hk α N N₁ N₂ B J t hN hN₁ hN₂ hα hN8 hNN hB1 hJB Lam Kc D₀ hLam hD₀ hKc hΔ
  have hT0 : 0 < T := by linarith
  have hQ0 : 0 < Q := by linarith
  have hN0 : 0 < N := by linarith
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  set G : ℕ := ⌊N⌋₊ * ⌊N⌋₊ with hG
  set Ii : ℕ := Nat.clog 2 G with hIi
  set Z := (1 + ‖(ε : ℂ) + t * I‖) ^ 4 with hZ
  have hZ1 : 1 ≤ Z := one_le_pow₀ (by linarith [norm_nonneg ((ε : ℂ) + t * I)])
  set cnt := (Cd * (G : ℝ) ^ ε) * (J + 2 : ℕ) * (Cs * (B : ℝ) ^ ε * ((k * G : ℕ) : ℝ) ^ ε) *
    (Ii + 2 : ℕ) with hcnt
  set En := Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) * (((G * k * B : ℕ) : ℝ)) ^ ε *
    ((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * ((k : ℝ) * N) ^ (3 * ε) * Bw * (Q ^ 2 * k * T * D₀ / N) with hEn
  set Ef := (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * N ^ 4)) *
    (Cf * T / T ^ n / Lam ^ n) * N ^ 2 with hEf
  have hcnt0 : 0 ≤ cnt := by positivity
  have hEn0 : 0 ≤ En := by
    rw [hEn]; lift T to NNReal using hT0.le; lift Bw to NNReal using hBw
    lift D₀ to NNReal using hD₀; lift N to NNReal using hN0.le; positivity
  have hf0 : 0 ≤ Cf * T / T ^ n / Lam ^ n :=
    div_nonneg (div_nonneg (mul_nonneg hCf hT0.le) (pow_nonneg hT0.le _)) (pow_nonneg hLam.le _)
  have hEf0 : 0 ≤ Ef := by
    rw [hEf]; lift Q to NNReal using hQ0.le; lift N to NNReal using hN0.le
    exact mul_nonneg (mul_nonneg (by positivity) hf0) (by positivity)
  -- each gcd parameter
  have hg : ∀ g₁ ∈ Icc 1 ⌊N⌋₊, ∀ g₂ ∈ Icc 1 ⌊N⌋₊, ∀ e₁ e₂ : ℕ,
      ‖∑ u ∈ pairs (N / (g₁ * g₂)), ∑ v ∈ pairs (N / (g₁ * g₂)),
        redCoeff N α g₁ g₂ e₁ e₂ u * conj (redCoeff N α g₁ g₂ e₁ e₂ v) *
          restInf w Q T ε k B J (g₁ * g₂) (u.1 * v.2) (v.1 * u.2) t‖ ≤
        Z * (cnt * (En + Ef)) *
          ∑ u ∈ pairs (N / (g₁ * g₂)), ‖redCoeff N α g₁ g₂ e₁ e₂ u‖ ^ 2 := by
    intro g₁ hg₁ g₂ hg₂ e₁ e₂
    obtain ⟨hg₁1, hg₁N⟩ := mem_Icc.1 hg₁
    obtain ⟨hg₂1, hg₂N⟩ := mem_Icc.1 hg₂
    have hg₁0 : g₁ ≠ 0 := by omega
    have hg₂0 : g₂ ≠ 0 := by omega
    have hg₁' : (1 : ℝ) ≤ g₁ := by exact_mod_cast hg₁1
    have hg₂' : (1 : ℝ) ≤ g₂ := by exact_mod_cast hg₂1
    set g := g₁ * g₂ with hgdef
    have hgc : (g : ℝ) = (g₁ : ℝ) * g₂ := by rw [hgdef]; push_cast; ring
    have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg1
    have hgG : g ≤ G := Nat.mul_le_mul hg₁N hg₂N
    set N' := N / ((g₁ : ℝ) * g₂) with hN'
    have hN'0 : 0 < N' := by positivity
    have hN'N : N' ≤ N := div_le_self hN0.le (by nlinarith)
    have hgN' : (g : ℝ) * N' = N := by rw [hgc, hN']; field_simp
    have hbox := boxSupp_redCoeff (N := N) hα hg₁0 hg₂0 e₁ e₂
    have h8 : N' ≤ 8 * (N₁ / g₁ * (N₂ / g₂)) := by
      rw [hN', div_le_iff₀ (by positivity)]
      have : 8 * (N₁ / g₁ * (N₂ / g₂)) * (g₁ * g₂) = 8 * (N₁ * N₂) := by field_simp
      linarith
    have hI : (⌊N'⌋₊ : ℝ) * ⌊N'⌋₊ ≤ 2 ^ Ii := by
      have h1 : ⌊N'⌋₊ ≤ ⌊N⌋₊ := Nat.floor_le_floor hN'N
      have h2 : ⌊N'⌋₊ * ⌊N'⌋₊ ≤ 2 ^ Ii :=
        (Nat.mul_le_mul h1 h1).trans (Nat.le_pow_clog (by norm_num) G)
      exact_mod_cast h2
    have hKc' : 32768 * g * (N₁ / g₁ * (N₂ / g₂)) ^ 2 * (1024 * T * Lam ^ 2 + 1400 * Lam) /
        (k * Q ^ 2) ≤ Kc := by
      refine le_trans ?_ hKc
      have hpos : 0 ≤ 1024 * T * Lam ^ 2 + 1400 * Lam := by positivity
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ hpos
      have e : (g : ℝ) * (N₁ / g₁ * (N₂ / g₂)) ^ 2 = (N₁ * N₂) ^ 2 / g := by
        rw [hgc]; field_simp
      rw [mul_assoc, e]
      have h1 : (N₁ * N₂) ^ 2 / g ≤ (N₁ * N₂) ^ 2 := div_le_self (sq_nonneg _) hg'
      have h2 : (N₁ * N₂) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) hNN 2
      linarith
    have hΔg : ∀ (X R U : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ ℓ → X ≤ g →
        X * R ^ 2 * ℓ * U ≤ Kc → YoungBound allΘ R ℓ U N' (D₀ / X) := by
      intro X R U ℓ hX hR hU hℓ hXg hc
      have := hΔ X R U g ℓ hX hR hU hg' hℓ hc hXg
      have hNg : N / (g : ℝ) = N' := by rw [hgc, hN']
      rw [hNg] at this
      exact this
    have hb := hbil T Bw hT hB Q k g hQ hk hg1 (redCoeff N α g₁ g₂ e₁ e₂) N' (N₁ / g₁) (N₂ / g₂)
      B J Ii t hN'0 (by positivity) (by positivity) hbox h8 hI hJB Lam Kc D₀ hLam hD₀ hKc' hΔg
    refine hb.trans ?_
    set S' := ∑ u ∈ pairs N', ‖redCoeff N α g₁ g₂ e₁ e₂ u‖ ^ 2
    have hS' : 0 ≤ S' := sum_nonneg fun _ _ ↦ by positivity
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hS'
    -- the count
    have hc1 : (#g.divisors : ℝ) ≤ Cd * (G : ℝ) ^ ε :=
      (hd g (by omega)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hgG) hε.le) (by linarith))
    have hc2 : (#((Icc 1 B).filter fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ k * g) : ℝ) ≤
        Cs * (B : ℝ) ^ ε * ((k * G : ℕ) : ℝ) ^ ε :=
      (hs (k * g) B (Nat.mul_ne_zero (by omega) (by omega)) hB1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.mul_le_mul_left k hgG) hε.le)
        (by positivity))
    have hcount : (#g.divisors : ℝ) * (J + 2 : ℕ) *
        (#((Icc 1 B).filter fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ k * g) : ℝ) * (Ii + 2 : ℕ) ≤ cnt := by
      rw [hcnt]; gcongr
    -- the size
    have hnear : Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) * (((g * k * B : ℕ) : ℝ)) ^ ε *
        ((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * (((k * g : ℕ) : ℝ) * N') ^ (3 * ε) *
        (1 + ‖(ε : ℂ) + t * I‖) ^ 4 * Bw * (Q ^ 2 * k * T * D₀ / (g * N')) ≤ Z * En := by
      have e1 : ((k * g : ℕ) : ℝ) * N' = k * N := by rw [← hgN']; push_cast; ring
      have e2 : (((g * k * B : ℕ) : ℝ)) ^ ε ≤ (((G * k * B : ℕ) : ℝ)) ^ ε :=
        Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast Nat.mul_le_mul_right B (Nat.mul_le_mul_right k hgG)) hε.le
      rw [e1, hgN', hEn, ← hZ]
      have h0 : 0 ≤ Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) := by positivity
      have h3 : 0 ≤ ((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * ((k : ℝ) * N) ^ (3 * ε) * Z * Bw *
          (Q ^ 2 * k * T * D₀ / N) := by
        rw [hZ]; lift T to NNReal using hT0.le; lift Bw to NNReal using hBw
        lift D₀ to NNReal using hD₀; lift N to NNReal using hN0.le; positivity
      calc Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) * (((g * k * B : ℕ) : ℝ)) ^ ε *
            ((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * ((k : ℝ) * N) ^ (3 * ε) * Z * Bw *
            (Q ^ 2 * k * T * D₀ / N)
          = (Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ)) * (((g * k * B : ℕ) : ℝ)) ^ ε *
            (((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * ((k : ℝ) * N) ^ (3 * ε) * Z * Bw *
            (Q ^ 2 * k * T * D₀ / N)) := by ring
        _ ≤ (Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ)) * (((G * k * B : ℕ) : ℝ)) ^ ε *
            (((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * ((k : ℝ) * N) ^ (3 * ε) * Z * Bw *
            (Q ^ 2 * k * T * D₀ / N)) := by gcongr
        _ = _ := by ring
    have hfar : (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * g * N' ^ 4)) *
        (Cf * T / T ^ n / Lam ^ n) * (#(pairs N') : ℝ) ≤ Z * Ef := by
      have e1 : (g : ℝ) * N' ^ 4 ≤ N ^ 4 := by
        have : (g : ℝ) * N' ^ 4 = N ^ 4 / g ^ 3 := by rw [← hgN']; field_simp
        rw [this, div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (g : ℝ) ^ 3 := one_le_pow₀ hg'
        nlinarith [pow_pos hN0 4]
      have e2 : (#(pairs N') : ℝ) ≤ N ^ 2 :=
        (card_pairs_le_sq hN'0.le).trans (pow_le_pow_left₀ hN'0.le hN'N 2)
      have hK0 : 0 ≤ Kp * (Q * k) * (1 + k * B * B * Q) * B := by
        lift Q to NNReal using hQ0.le; positivity
      have e3 : Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * g * N' ^ 4) ≤
          Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * N ^ 4) := by
        have e3' : (k : ℝ) * g * N' ^ 4 ≤ k * N ^ 4 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg k)
        exact mul_le_mul_of_nonneg_left e3' hK0
      calc _ ≤ (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * N ^ 4)) *
            (Cf * T / T ^ n / Lam ^ n) * N ^ 2 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e3
              (by positivity)) hf0) e2 (by positivity)
              (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hK0 (by positivity))) hf0)
        _ = Ef := by rw [hEf]
        _ ≤ Z * Ef := le_mul_of_one_le_left hEf0 hZ1
    calc _ ≤ cnt * (Z * En + Z * Ef) := by
          refine mul_le_mul hcount (add_le_add hnear hfar) (by positivity) hcnt0
      _ = Z * (cnt * (En + Ef)) := by ring
  rw [hTot_eq_reduced]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ‖∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
        (μ e₁ : ℂ) * (μ e₂ : ℂ) * ∑ u ∈ pairs (N / (g₁ * g₂)), ∑ v ∈ pairs (N / (g₁ * g₂)),
          redCoeff N α g₁ g₂ e₁ e₂ u * conj (redCoeff N α g₁ g₂ e₁ e₂ v) *
            restInf w Q T ε k B J (g₁ * g₂) (u.1 * v.2) (v.1 * u.2) t‖
      ≤ ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
          Z * (cnt * (En + Ef)) *
            ∑ x ∈ pairs N, (if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then ‖α x‖ ^ 2 else 0) := by
        refine sum_le_sum fun g₁ hg₁ ↦ (norm_sum_le _ _).trans (sum_le_sum fun g₂ hg₂ ↦
          (norm_sum_le _ _).trans (sum_le_sum fun e₁ _ ↦ (norm_sum_le _ _).trans
            (sum_le_sum fun e₂ _ ↦ ?_)))
        have hg₁0 : g₁ ≠ 0 := by have := (mem_Icc.1 hg₁).1; omega
        have hg₂0 : g₂ ≠ 0 := by have := (mem_Icc.1 hg₂).1; omega
        rw [norm_mul, ← sum_norm_redCoeff_sq α hg₁0 hg₂0 e₁ e₂]
        have hμ : ‖(μ e₁ : ℂ) * (μ e₂ : ℂ)‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
          exact mul_le_one₀ (by exact_mod_cast abs_moebius_le_one) (abs_nonneg _)
            (by exact_mod_cast abs_moebius_le_one)
        exact (mul_le_of_le_one_left (norm_nonneg _) hμ).trans (hg g₁ hg₁ g₂ hg₂ e₁ e₂)
    _ = Z * (cnt * (En + Ef)) * ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊,
          ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
            ∑ x ∈ pairs N, (if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then ‖α x‖ ^ 2 else 0) := by
        rw [mul_sum]; refine sum_congr rfl fun g₁ _ ↦ ?_
        rw [mul_sum]; refine sum_congr rfl fun g₂ _ ↦ ?_
        rw [mul_sum]; refine sum_congr rfl fun e₁ _ ↦ ?_
        rw [mul_sum]
    _ ≤ Z * (cnt * (En + Ef)) * (Cm * N ^ ε * ∑ x ∈ pairs N, ‖α x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hm N α hN0.le) (by positivity)
    _ = _ := by ring

end total


/-- The size of `H_∞(y)/(1 + |s|)^4`, as produced by `exists_hTot_le`. -/
noncomputable def shiftBound (Cn Cf Kp Cd Cs Cm ε : ℝ) (n : ℕ) (T Bw Q : ℝ) (k : ℕ) (N : ℝ)
    (B J : ℕ) (Lam D₀ : ℝ) : ℝ :=
  ((Cd * ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) ^ ε) * (J + 2 : ℕ) *
      (Cs * (B : ℝ) ^ ε * ((k * (⌊N⌋₊ * ⌊N⌋₊) : ℕ) : ℝ) ^ ε) *
      (Nat.clog 2 (⌊N⌋₊ * ⌊N⌋₊) + 2 : ℕ)) *
    (Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) * ((((⌊N⌋₊ * ⌊N⌋₊) * k * B : ℕ) : ℝ)) ^ ε *
        ((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * ((k : ℝ) * N) ^ (3 * ε) * Bw *
        (Q ^ 2 * k * T * D₀ / N) +
      (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * N ^ 4)) *
        (Cf * T / T ^ n / Lam ^ n) * N ^ 2) * (Cm * N ^ ε)

/-- **The shifted term `O₊' = (1/2π) ∫ Φ(y) H_∞(y) dy`.** -/
theorem exists_shiftTotal_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (w : YWeight) (n : ℕ) :
    ∃ Cn Cf Kp Cd Cs Cm Iφ : ℝ, 0 ≤ Cn ∧ 0 ≤ Cf ∧ 0 < Kp ∧ 1 ≤ Cd ∧ 1 ≤ Cs ∧ 1 ≤ Cm ∧ 0 ≤ Iφ ∧
    ∀ (T Bw : ℝ), 1 ≤ T → (∀ x, w.w x ≤ Bw) → ∀ (Q : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k →
    ∀ (α : ℕ × ℕ → ℂ) (N N₁ N₂ : ℝ) (B J : ℕ), 1 ≤ N → 0 < N₁ → 0 < N₂ →
    BoxSupp α N₁ N₂ → N ≤ 8 * (N₁ * N₂) → N₁ * N₂ ≤ N → 1 ≤ B →
    4 * 2 ^ (J + 1) / (k * Q) ≤ B →
    ∀ Lam Kc D₀ : ℝ, 0 < Lam → 0 ≤ D₀ →
    32768 * N ^ 2 * (1024 * T * Lam ^ 2 + 1400 * Lam) / (k * Q ^ 2) ≤ Kc →
    (∀ (X R U C : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ C → 1 ≤ ℓ →
      X * R ^ 2 * ℓ * U ≤ Kc → X ≤ C → YoungBound allΘ R ℓ U (N / C) (D₀ / X)) →
    ‖1 / (2 * Real.pi) * ∫ t, phiLine (wDual w) ε t * hTot w Q T N ε k B J α t‖ ≤
      Iφ * shiftBound Cn Cf Kp Cd Cs Cm ε n T Bw Q k N B J Lam D₀ * ∑ x ∈ pairs N, ‖α x‖ ^ 2 := by
  obtain ⟨Cn, Cf, Kp, Cd, Cs, Cm, hCn, hCf, hKp, hCd, hCs, hCm, h⟩ :=
    exists_hTot_le hε hε1.le w n
  set Φw := fun t : ℝ ↦ ‖phiLine (wDual w) ε t‖ * (1 + ‖(ε : ℂ) + t * I‖) ^ 4 with hΦw
  have hint : Integrable Φw := integrable_phiLine_weight (wDual w) hε hε1
  refine ⟨Cn, Cf, Kp, Cd, Cs, Cm, 1 / (2 * Real.pi) * ∫ t, Φw t, hCn, hCf, hKp, hCd, hCs, hCm,
    mul_nonneg (by positivity) (integral_nonneg fun t ↦ by positivity), ?_⟩
  intro T Bw hT hB Q k hQ hk α N N₁ N₂ B J hN hN₁ hN₂ hα hN8 hNN hB1 hJB Lam Kc D₀ hLam hD₀ hKc hΔ
  set K := shiftBound Cn Cf Kp Cd Cs Cm ε n T Bw Q k N B J Lam D₀ * ∑ x ∈ pairs N, ‖α x‖ ^ 2
  have hpt : ∀ t, ‖phiLine (wDual w) ε t * hTot w Q T N ε k B J α t‖ ≤ Φw t * K := by
    intro t
    rw [norm_mul]
    have := h T Bw hT hB Q k hQ hk α N N₁ N₂ B J t hN hN₁ hN₂ hα hN8 hNN hB1 hJB Lam Kc D₀ hLam
      hD₀ hKc hΔ
    calc ‖phiLine (wDual w) ε t‖ * ‖hTot w Q T N ε k B J α t‖
        ≤ ‖phiLine (wDual w) ε t‖ * ((1 + ‖(ε : ℂ) + t * I‖) ^ 4 *
            shiftBound Cn Cf Kp Cd Cs Cm ε n T Bw Q k N B J Lam D₀ * ∑ x ∈ pairs N, ‖α x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = Φw t * K := by simp only [hΦw, K]; ring
  rw [norm_mul]
  have h1 : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have h2 := norm_integral_le_of_norm_le (hint.mul_const K) (Filter.Eventually.of_forall hpt)
  rw [integral_mul_const] at h2
  calc ‖(1 / (2 * Real.pi) : ℂ)‖ * ‖∫ t, phiLine (wDual w) ε t * hTot w Q T N ε k B J α t‖
      ≤ 1 / (2 * Real.pi) * ((∫ t, Φw t) * K) := by
        rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by simp only [K]; ring

end Young.Hybrid
