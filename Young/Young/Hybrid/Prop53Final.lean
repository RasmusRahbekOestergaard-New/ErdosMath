/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Prop53Shift
import Young.Hybrid.SmoothCount

/-!
# Bounding the shifted integral `S'_{≤Y}` (blueprint, Prop. 5.3)

* `sum_allPrim_dyadic`: a sum over primitive characters of conductor `c ≤ M`, `(c, ℓ) = 1`,
  splits into the dyadic families `primFam (2^j) ℓ`, `j ≤ ⌈log₂ M⌉`.
* `norm_piece_le`: each `(r, S)`-piece of `H(y)` is bounded by `norm_family_le` and the
  `Δ`-bounds at `(2^j, rk, U, N)`.
* `norm_shiftH_le`: the pointwise bound for `H(y)`, uniform in `y`.
* `div_totient_le_rpow`, `norm_kappa_le`, `clog_add_one_le`, `sum_r_le`: the counting bounds
  (`n/φ(n) ≪ n^ε`, `|κ| ≪ Q^ε Y^{2ε}`, `log ≪ M^ε`, smooth `r` cost `(Yk)^{3ε}`).
* `norm_smallShift_le`: **the shifted integral is acceptable**,
  `|S'_{≤Y}| ≪ Q^ε Y^{2ε} (Yk)^{3ε} (kN)^{3ε} D ‖α‖²` when `Δ(2^j, rk, U, N) ≤ D` for all
  `k`-smooth `r ≤ Y`, `2^j ≤ 2Y/r` and `U ∈ {T/2, T, 2T}`. In the application `Y ≍ N/(QkT)` up
  to `(QkTN)^{O(ε)}`, so `R²ℓU ≤ 8Y²kT` is the `Δ'` constraint at `N/(kQT)` up to the window.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

theorem mem_primFam {R : ℝ} {ℓ : ℕ} {x : Σ j : ℕ, DirichletCharacter ℂ j} :
    x ∈ primFam R ℓ ↔ (1 ≤ x.1 ∧ x.1 ≤ ⌊R⌋₊ ∧ R / 2 < (x.1 : ℝ) ∧ Nat.Coprime x.1 ℓ) ∧
      x.2.IsPrimitive := by
  classical
  unfold primFam moduli
  rw [mem_sigma, mem_filter, mem_filter, mem_Icc]
  simp [and_assoc]

theorem two_pow_div_lt_of_clog {c : ℕ} (hc : 1 ≤ c) :
    (2 : ℝ) ^ (Nat.clog 2 c) / 2 < c := by
  rcases Nat.eq_or_lt_of_le hc with h | h
  · subst h; norm_num
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have hj : 1 ≤ Nat.clog 2 c := Nat.one_le_iff_ne_zero.2 fun h0 ↦ by
      have := Nat.le_pow_clog (b := 2) (by norm_num) c
      rw [h0] at this; omega
    have e : (2 : ℝ) ^ (Nat.clog 2 c) = 2 * 2 ^ (Nat.clog 2 c).pred := by
      rw [← pow_succ']; congr 1; rw [Nat.pred_eq_sub_one]; omega
    rw [e]
    have : ((2 ^ (Nat.clog 2 c).pred : ℕ) : ℝ) < c := by exact_mod_cast h1
    push_cast at this
    linarith

/-- **Dyadic decomposition** of a sum over primitive characters with `c ≤ M ≤ B`, `(c, ℓ) = 1`. -/
theorem sum_allPrim_dyadic {B M ℓ : ℕ} (hMB : M ≤ B) (f : (Σ j : ℕ, DirichletCharacter ℂ j) → ℂ)
    (hf : ∀ x, f x ≠ 0 → x.1 ≤ M ∧ Nat.Coprime x.1 ℓ) :
    ∑ x ∈ allPrim B, f x = ∑ j ∈ range (Nat.clog 2 M + 1), ∑ x ∈ primFam (2 ^ j) ℓ, f x := by
  classical
  rw [← sum_filter_of_ne (p := fun x ↦ x.1 ≤ M ∧ Nat.Coprime x.1 ℓ) fun x _ h ↦ hf x h]
  have hR : ∀ j, ∑ x ∈ primFam (2 ^ j) ℓ, f x =
      ∑ x ∈ (primFam (2 ^ j) ℓ).filter (fun x ↦ x.1 ≤ M), f x := fun j ↦
    (sum_filter_of_ne fun x _ h ↦ (hf x h).1).symm
  simp_rw [hR]
  rw [← sum_biUnion]
  · refine sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [mem_filter, mem_biUnion, mem_range, mem_allPrim, mem_primFam]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, hp⟩, hM, hcop⟩
      refine ⟨Nat.clog 2 x.1, Nat.lt_succ_of_le (Nat.clog_mono_right 2 hM), ⟨⟨h1, ?_,
        two_pow_div_lt_of_clog h1, hcop⟩, hp⟩, hM⟩
      refine Nat.le_floor ?_
      exact_mod_cast Nat.le_pow_clog (b := 2) (by norm_num) x.1
    · rintro ⟨j, -, ⟨⟨h1, -, -, hcop⟩, hp⟩, hM⟩
      exact ⟨⟨⟨h1, hM.trans hMB⟩, hp⟩, hM, hcop⟩
  · intro i _ j _ hij
    refine disjoint_left.2 fun x hxi hxj ↦ ?_
    simp only [mem_filter, mem_primFam] at hxi hxj
    obtain ⟨⟨⟨-, hi1, hi2, -⟩, -⟩, -⟩ := hxi
    obtain ⟨⟨⟨-, hj1, hj2, -⟩, -⟩, -⟩ := hxj
    have hi1' : (x.1 : ℝ) ≤ 2 ^ i := (Nat.cast_le.2 hi1).trans (Nat.floor_le (by positivity))
    have hj1' : (x.1 : ℝ) ≤ 2 ^ j := (Nat.cast_le.2 hj1).trans (Nat.floor_le (by positivity))
    rcases lt_or_gt_of_ne hij with h | h
    · have : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at this
      linarith
    · have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at this
      linarith

theorem two_pow_clog_le {M : ℕ} (hM : 1 ≤ M) : (2 : ℝ) ^ (Nat.clog 2 M) ≤ 2 * M := by
  have := two_pow_div_lt_of_clog hM
  linarith

theorem coprime_mul_of_smooth {c k r : ℕ} (hck : Nat.Coprime c k)
    (hr : ∀ p, p.Prime → p ∣ r → p ∣ k) : Nat.Coprime c (r * k) := by
  refine Nat.Coprime.mul_right (Nat.coprime_of_dvd fun p hp hpc hpr ↦ ?_) hck
  have h1 : Nat.Coprime p k := Nat.Coprime.coprime_dvd_left hpc hck
  exact (Nat.Prime.coprime_iff_not_dvd hp).1 h1 (hr p hp hpr)

open scoped Classical in
theorem kappa_ne_zero {Q Y ε : ℝ} {k r : ℕ} {y : ℝ} {c : ℕ} (h : kappa Q Y ε k r y c ≠ 0) :
    ((c * r : ℕ) : ℝ) ≤ Y ∧ Nat.Coprime c k := by
  unfold kappa at h
  by_contra h'
  exact h (if_neg h')

theorem le_floor_div_of_mul_le {c r : ℕ} {Y : ℝ} (hr : 1 ≤ r) (h : ((c * r : ℕ) : ℝ) ≤ Y) :
    c ≤ ⌊Y / r⌋₊ := by
  refine Nat.le_floor ?_
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [le_div_iff₀ hr']
  exact_mod_cast h

/-- **The `(r, S)`-piece**: with `Δ`-bounds `D` at `(2^j, rk, U, N)` for the dyadic heights
`U ∈ {T/2, T, 2T}` and `2^j ≤ 2Y/r`, and `|κ_r| ≤ K`,
`φ(rk) |Σ_χ κ_r(c) B_{r,S}(χ)| ≤ L K B_w (3/2) D Σ (|A^S|² + |A'^S|²)` with
`L = ⌈log₂ ⌊Y/r⌋⌉ + 1`. -/
theorem norm_piece_le (w : YWeight) {Q T N Y ε B D K : ℝ} {k r : ℕ} (hT : 0 < T)
    (hB : ∀ x, w.w x ≤ B) (hk : 1 ≤ k) (hr : 1 ≤ r) (hrY : (r : ℝ) ≤ Y) (hYQ : Y ≤ 2 * Q)
    (hsm : ∀ p, p.Prime → p ∣ r → p ∣ k) (α : ℕ × ℕ → ℂ) (S : Finset ℕ) (y : ℝ)
    (hκ : ∀ c, ‖kappa Q Y ε k r y c‖ ≤ K)
    (hD : ∀ j : ℕ, (2 : ℝ) ^ j ≤ 2 * Y / r → ∀ U : ℝ, (U = T / 2 ∨ U = T ∨ U = 2 * T) →
      YoungBound allΘ (2 ^ j) (r * k) U N D) :
    ((r * k).totient : ℝ) * ‖∑ x ∈ allPrim ⌊2 * Q⌋₊,
        kappa Q Y ε k r y x.1 * sepForm w T N ε k r α S y x‖ ≤
      (Nat.clog 2 ⌊Y / r⌋₊ + 1 : ℕ) * (K * B * (3 / 2 * D *
        ∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
          ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2))) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hM1 : 1 ≤ ⌊Y / r⌋₊ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hr0]; linarith)
  have hMB : ⌊Y / r⌋₊ ≤ ⌊2 * Q⌋₊ := Nat.floor_mono (by
    rw [div_le_iff₀ hr0]
    nlinarith [show (1 : ℝ) ≤ r by exact_mod_cast hr, show (0 : ℝ) ≤ Y by linarith])
  rw [sum_allPrim_dyadic (ℓ := r * k) hMB _ fun x hx ↦ by
    have h := kappa_ne_zero (left_ne_zero_of_mul hx)
    exact ⟨le_floor_div_of_mul_le hr h.1, coprime_mul_of_smooth h.2 hsm⟩]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun j hj ↦ ?_).trans (le_of_eq (by rw [sum_const, card_range, nsmul_eq_mul]))
  have hj2 : (2 : ℝ) ^ j ≤ 2 * Y / r := by
    have h1 : (2 : ℝ) ^ j ≤ 2 ^ (Nat.clog 2 ⌊Y / r⌋₊) :=
      pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 (mem_range.1 hj))
    have h2 := two_pow_clog_le hM1
    have h3 : (⌊Y / r⌋₊ : ℝ) ≤ Y / r := Nat.floor_le (div_nonneg (by linarith) hr0.le)
    rw [mul_div_assoc]
    linarith
  have hℓ : 1 ≤ r * k := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h := norm_family_le w hT hB hℓ (2 ^ j) N (kappa Q Y ε k r y) hκ
    (sepCoeff α k S (ε + y * Complex.I)) (sepCoeff' α k S (ε + y * Complex.I))
  refine h.trans ?_
  have hK : 0 ≤ K := (norm_nonneg _).trans (hκ 0)
  have hB0 : 0 ≤ B := (w.nonneg 0).trans (hB 0)
  have hb : ∀ U, (U = T / 2 ∨ U = T ∨ U = 2 * T) →
      (youngSum allΘ (2 ^ j) (r * k) U N (sepCoeff α k S (ε + y * Complex.I)) +
        youngSum allΘ (2 ^ j) (r * k) U N (sepCoeff' α k S (ε + y * Complex.I))) / 2 ≤
      D * (∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
          ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2)) / 2 := by
    intro U hU
    have h1 := hD j hj2 U hU (sepCoeff α k S (ε + y * Complex.I))
    have h2 := hD j hj2 U hU (sepCoeff' α k S (ε + y * Complex.I))
    rw [sum_add_distrib, mul_add]
    linarith
  have := add_le_add (add_le_add (hb (T / 2) (Or.inl rfl)) (hb T (Or.inr (Or.inl rfl))))
    (hb (2 * T) (Or.inr (Or.inr rfl)))
  calc K * B * ((youngSum allΘ (2 ^ j) (r * k) (T / 2) N (sepCoeff α k S (↑ε + ↑y * Complex.I)) +
            youngSum allΘ (2 ^ j) (r * k) (T / 2) N (sepCoeff' α k S (↑ε + ↑y * Complex.I))) / 2 +
          (youngSum allΘ (2 ^ j) (r * k) T N (sepCoeff α k S (↑ε + ↑y * Complex.I)) +
              youngSum allΘ (2 ^ j) (r * k) T N (sepCoeff' α k S (↑ε + ↑y * Complex.I))) / 2 +
          (youngSum allΘ (2 ^ j) (r * k) (2 * T) N (sepCoeff α k S (↑ε + ↑y * Complex.I)) +
              youngSum allΘ (2 ^ j) (r * k) (2 * T) N (sepCoeff' α k S (↑ε + ↑y * Complex.I))) / 2)
      ≤ K * B * (D * (∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
          ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2)) / 2 +
        D * (∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
          ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2)) / 2 +
        D * (∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
          ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2)) / 2) :=
        mul_le_mul_of_nonneg_left this (mul_nonneg hK hB0)
    _ = _ := by ring

open scoped Classical in
theorem kappa_eq_zero_of_lt {Q Y ε : ℝ} {k r : ℕ} {y : ℝ} {c : ℕ} (hc : 1 ≤ c) (hr : Y < r) :
    kappa Q Y ε k r y c = 0 := by
  by_contra h
  have h1 := (kappa_ne_zero h).1
  have : (r : ℝ) ≤ ((c * r : ℕ) : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith [show (0 : ℝ) ≤ r from Nat.cast_nonneg r]
  linarith

open scoped Classical in
/-- **Pointwise bound for `H(y)`.** -/
theorem norm_shiftH_le (w : YWeight) {Q T N Y ε B D K K₃ : ℝ} {k : ℕ} (hT : 0 < T)
    (hB : ∀ x, w.w x ≤ B) (hk : 1 ≤ k) (hε : 0 < ε) (hYQ : Y ≤ 2 * Q) (hD0 : 0 ≤ D)
    (α : ℕ × ℕ → ℂ) (y : ℝ) (hκ : ∀ r c, ‖kappa Q Y ε k r y c‖ ≤ K)
    (hD : ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Y → (∀ p, p.Prime → p ∣ r → p ∣ k) →
      ∀ j : ℕ, (2 : ℝ) ^ j ≤ 2 * Y / r → ∀ U : ℝ, (U = T / 2 ∨ U = T ∨ U = 2 * T) →
        YoungBound allΘ (2 ^ j) (r * k) U N D)
    (hsep : ∑ S ∈ (primeBox k N).powerset, ‖∏ p ∈ S, sepF (ε + y * Complex.I) p‖ *
        ∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
          ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2) ≤ K₃ * ∑ u ∈ pairs N, ‖α u‖ ^ 2) :
    ‖shiftH w Q T N Y ε k α y‖ ≤
      ∑ r ∈ moduliW Q, (if (r : ℝ) ≤ Y ∧ ∀ p, p.Prime → p ∣ r → p ∣ k then
        ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * (Nat.clog 2 ⌊Y / r⌋₊ + 1 : ℕ) else 0) *
        (K * B * (3 / 2 * D * (K₃ * ∑ u ∈ pairs N, ‖α u‖ ^ 2))) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hκ 0 0)
  have hB0 : 0 ≤ B := (w.nonneg 0).trans (hB 0)
  rw [shiftH_eq w (by omega) hε α y]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr ↦ ?_)
  have hr1 := one_le_of_mem_moduliW hr
  refine (norm_sum_le _ _).trans ?_
  by_cases hsm : ∀ p, p.Prime → p ∣ r → p ∣ k
  swap
  · simp [hsm]
  by_cases hrY : (r : ℝ) ≤ Y
  swap
  · push Not at hrY
    have h0 : ∀ x ∈ allPrim ⌊2 * Q⌋₊, kappa Q Y ε k r y x.1 = 0 := fun x hx ↦
      kappa_eq_zero_of_lt (mem_allPrim.1 hx).1.1 hrY
    rw [if_neg (show ¬ ((r : ℝ) ≤ Y ∧ ∀ p, p.Prime → p ∣ r → p ∣ k) from
      fun h ↦ (not_le.2 hrY) h.1), zero_mul]
    refine le_of_eq (sum_eq_zero fun S _ ↦ ?_)
    rw [sum_eq_zero fun x hx ↦ by rw [h0 x hx, zero_mul]]
    simp
  rw [if_pos (show (r : ℝ) ≤ Y ∧ ∀ p, p.Prime → p ∣ r → p ∣ k from ⟨hrY, hsm⟩)]
  have hφ : (0 : ℝ) < ((r * k).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (by positivity)
  set L : ℝ := ((Nat.clog 2 ⌊Y / r⌋₊ + 1 : ℕ) : ℝ)
  have hpt : ∀ S ∈ (primeBox k N).powerset,
      ‖((if ∀ p, p.Prime → p ∣ r → p ∣ k then ((r * k : ℕ) : ℂ) else 0) *
          ∏ p ∈ S, sepF (ε + y * Complex.I) p) *
        ∑ x ∈ allPrim ⌊2 * Q⌋₊, kappa Q Y ε k r y x.1 * sepForm w T N ε k r α S y x‖ ≤
      ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * L * (K * B * (3 / 2 * D)) *
        (‖∏ p ∈ S, sepF (ε + y * Complex.I) p‖ *
          ∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
            ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2)) := by
    intro S _
    have h := norm_piece_le w hT hB hk hr1 hrY hYQ hsm α S y (hκ r) (hD r hr1 hrY hsm)
    rw [if_pos hsm, norm_mul, norm_mul, Complex.norm_natCast]
    have h' : ‖∑ x ∈ allPrim ⌊2 * Q⌋₊, kappa Q Y ε k r y x.1 * sepForm w T N ε k r α S y x‖ ≤
        L * (K * B * (3 / 2 * D * ∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
          ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2))) / ((r * k).totient : ℝ) := by
      rw [le_div_iff₀ hφ, mul_comm]; exact h
    calc ((r * k : ℕ) : ℝ) * ‖∏ p ∈ S, sepF (ε + y * Complex.I) p‖ *
          ‖∑ x ∈ allPrim ⌊2 * Q⌋₊, kappa Q Y ε k r y x.1 * sepForm w T N ε k r α S y x‖
        ≤ ((r * k : ℕ) : ℝ) * ‖∏ p ∈ S, sepF (ε + y * Complex.I) p‖ *
          (L * (K * B * (3 / 2 * D * ∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
          ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2))) / ((r * k).totient : ℝ)) :=
          mul_le_mul_of_nonneg_left h' (by positivity)
      _ = _ := by field_simp
  refine (sum_le_sum hpt).trans ?_
  rw [← mul_sum]
  have hc : 0 ≤ ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * L * (K * B * (3 / 2 * D)) := by
    positivity
  calc ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * L * (K * B * (3 / 2 * D)) *
        ∑ S ∈ (primeBox k N).powerset, ‖∏ p ∈ S, sepF (ε + y * Complex.I) p‖ *
          ∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
            ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2)
      ≤ ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * L * (K * B * (3 / 2 * D)) *
          (K₃ * ∑ u ∈ pairs N, ‖α u‖ ^ 2) := mul_le_mul_of_nonneg_left hsep hc
    _ = _ := by ring

/-- `n/φ(n) ≪_ε n^ε`. -/
theorem div_totient_le_rpow {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, n ≠ 0 → (n : ℝ) / (n.totient : ℝ) ≤ K * (n : ℝ) ^ ε := by
  obtain ⟨K, hK, hKb⟩ := prod_inv_one_sub_rpow_le hε
  refine ⟨K, hK, fun n hn ↦ ?_⟩
  have h := congrArg norm (div_totient_eq_prod hn)
  rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, norm_prod] at h
  rw [h]
  refine le_trans (prod_le_prod₀ (fun p _ ↦ norm_nonneg _) fun p hp ↦ ?_) (hKb n hn)
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
  rw [norm_div, Complex.norm_natCast, norm_natCast_sub_one hp']
  have h1 : (p : ℝ) ^ (-1 : ℝ) ≤ (p : ℝ) ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : (p : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have h3 : (p : ℝ) ^ (-1 : ℝ) = 1 / p := by rw [Real.rpow_neg_one, one_div]
  rw [h3] at h1
  rw [div_le_iff₀ (by linarith), ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
  have : 1 / (p : ℝ) * p = 1 := by field_simp
  nlinarith

open scoped Classical in
/-- `|κ_r(c)| ≪ Q^ε Y^{2ε}` on the line `Re s = ε`. -/
theorem norm_kappa_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Q Y : ℝ) (k r : ℕ) (y : ℝ) (c : ℕ), 0 < Q → 0 ≤ Y →
      ‖kappa Q Y ε k r y c‖ ≤ K * Q ^ ε * Y ^ (2 * ε) := by
  obtain ⟨K₁, hK₁, h₁⟩ := div_totient_le_rpow hε hε1
  obtain ⟨K₂, hK₂, h₂⟩ := norm_nuFac_le hε
  refine ⟨K₁ * K₂, by positivity, fun Q Y k r y c hQ hY ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc; simp [kappa]; positivity
  by_cases hr : r = 0
  · subst hr
    have hs : ((ε : ℂ) + y * Complex.I) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    simp [kappa, Complex.zero_cpow hs]; positivity
  by_cases hk : ((c * r : ℕ) : ℝ) ≤ Y ∧ Nat.Coprime c k
  swap
  · rw [show kappa Q Y ε k r y c = 0 from if_neg hk, norm_zero]; positivity
  unfold kappa
  rw [if_pos hk, norm_mul, norm_mul]
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hr
  have hcY : (c : ℝ) ≤ Y := by
    have := hk.1; push_cast at this; nlinarith
  have hX : 0 < Q / (r * c) := by positivity
  have hXQ : Q / (r * c) ≤ Q := div_le_self hQ.le (by nlinarith)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]
  have hre : ((ε : ℂ) + y * Complex.I).re = ε := by simp
  rw [hre]
  have e1 : ‖(c : ℂ) / (c.totient : ℂ)‖ = (c : ℝ) / (c.totient : ℝ) := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
  rw [e1]
  have a1 := h₁ c hc
  have a2 := h₂ c hc ((ε : ℂ) + y * Complex.I) hre.ge
  have a3 : (Q / (r * c)) ^ ε ≤ Q ^ ε := Real.rpow_le_rpow hX.le hXQ hε.le
  have a4 : (c : ℝ) ^ ε ≤ Y ^ ε := Real.rpow_le_rpow (by linarith) hcY hε.le
  have hY2 : Y ^ (2 * ε) = Y ^ ε * Y ^ ε := by
    rw [two_mul, Real.rpow_add' hY (by linarith)]
  rw [hY2]
  have b1 : (c : ℝ) / (c.totient : ℝ) ≤ K₁ * Y ^ ε :=
    a1.trans (mul_le_mul_of_nonneg_left a4 (by linarith))
  have b2 : ‖nuFac c ((ε : ℂ) + y * Complex.I)‖ ≤ K₂ * Y ^ ε :=
    a2.trans (mul_le_mul_of_nonneg_left a4 hK₂.le)
  calc (c : ℝ) / (c.totient : ℝ) * ((Q / (r * c)) ^ ε * ‖nuFac c ((ε : ℂ) + y * Complex.I)‖)
      ≤ (K₁ * Y ^ ε) * (Q ^ ε * (K₂ * Y ^ ε)) := by gcongr
    _ = K₁ * K₂ * Q ^ ε * (Y ^ ε * Y ^ ε) := by ring

/-- `⌈log₂ M⌉ + 1 ≪_ε M^ε`. -/
theorem clog_add_one_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ M : ℕ, 1 ≤ M → ((Nat.clog 2 M + 1 : ℕ) : ℝ) ≤ K * (M : ℝ) ^ ε := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 + 1 / (ε * Real.log 2), by have : 0 ≤ 1 / (ε * Real.log 2) := by positivity
                                       linarith, fun M hM ↦ ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMe : 1 ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM1 hε.le
  have hc : (Nat.clog 2 M : ℝ) ≤ 1 + (M : ℝ) ^ ε / (ε * Real.log 2) := by
    rcases Nat.eq_or_lt_of_le hM with h | h
    · subst h; simp; positivity
    · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
      have h2 : ((2 ^ (Nat.clog 2 M).pred : ℕ) : ℝ) < M := by exact_mod_cast h1
      push_cast at h2
      have h3 : ((Nat.clog 2 M).pred : ℝ) * Real.log 2 < Real.log M := by
        rw [← Real.log_pow]; exact Real.log_lt_log (by positivity) h2
      have h4 := Real.log_le_rpow_div (Nat.cast_nonneg M) hε
      have h5 : (Nat.clog 2 M : ℝ) ≤ (Nat.clog 2 M).pred + 1 := by
        rw [Nat.pred_eq_sub_one]
        rcases Nat.eq_zero_or_pos (Nat.clog 2 M) with h0 | h0
        · rw [h0]; simp
        · rw [Nat.cast_sub h0]; simp
      have h6 : ((Nat.clog 2 M).pred : ℝ) ≤ (M : ℝ) ^ ε / (ε * Real.log 2) := by
        rw [le_div_iff₀ (by positivity)]
        have := h3.le.trans h4
        rw [le_div_iff₀ hε] at this
        nlinarith
      linarith
  push_cast
  have : (M : ℝ) ^ ε / (ε * Real.log 2) = 1 / (ε * Real.log 2) * (M : ℝ) ^ ε := by ring
  nlinarith

open scoped Classical in
/-- **The `r`-sum**: `Σ_{r ≤ Y, r k-smooth} (rk/φ(rk)) (⌈log₂ ⌊Y/r⌋⌉ + 1) ≪_ε (Yk)^{3ε}`. -/
theorem sum_r_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Q Y : ℝ) (k : ℕ), 1 ≤ k → 1 ≤ Y →
      ∑ r ∈ moduliW Q, (if (r : ℝ) ≤ Y ∧ ∀ p, p.Prime → p ∣ r → p ∣ k then
        ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * (Nat.clog 2 ⌊Y / r⌋₊ + 1 : ℕ) else 0) ≤
        K * (Y * k) ^ (3 * ε) := by
  classical
  obtain ⟨K₁, hK₁, h₁⟩ := div_totient_le_rpow hε hε1
  obtain ⟨K₂, hK₂, h₂⟩ := clog_add_one_le hε
  obtain ⟨K₃, hK₃, h₃⟩ := card_smooth_le_rpow hε
  refine ⟨K₁ * K₂ * K₃, by positivity, fun Q Y k hk hY ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hYk : 1 ≤ Y * k := by nlinarith
  set F := ((Icc 1 ⌊Y⌋₊).filter fun n ↦ n.primeFactors ⊆ k.primeFactors)
  have hpt : ∀ r ∈ moduliW Q, (if (r : ℝ) ≤ Y ∧ ∀ p, p.Prime → p ∣ r → p ∣ k then
      ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * (Nat.clog 2 ⌊Y / r⌋₊ + 1 : ℕ) else 0) ≤
      if r ∈ F then K₁ * (Y * k) ^ ε * (K₂ * Y ^ ε) else 0 := by
    intro r hr
    have hr1 := one_le_of_mem_moduliW hr
    split_ifs with h hF hF
    · have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      have hrk : ((r * k : ℕ) : ℝ) ≤ Y * k := by
        push_cast; exact mul_le_mul_of_nonneg_right h.1 (by linarith)
      have a1 := h₁ (r * k) (by positivity)
      have a2 : ((r * k : ℕ) : ℝ) ^ ε ≤ (Y * k) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) hrk hε.le
      have hM : 1 ≤ ⌊Y / r⌋₊ := Nat.le_floor (by
        rw [Nat.cast_one, le_div_iff₀ (by linarith)]; linarith [h.1])
      have a3 := h₂ _ hM
      have a4 : (⌊Y / r⌋₊ : ℝ) ^ ε ≤ Y ^ ε := by
        refine Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.floor_le (by positivity)).trans ?_)
          hε.le
        exact div_le_self (by linarith) hr1'
      calc ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * (Nat.clog 2 ⌊Y / r⌋₊ + 1 : ℕ)
          ≤ (K₁ * (Y * k) ^ ε) * (K₂ * Y ^ ε) := by
            refine mul_le_mul (a1.trans (mul_le_mul_of_nonneg_left a2 (by linarith)))
              (a3.trans (mul_le_mul_of_nonneg_left a4 (by linarith))) (Nat.cast_nonneg _)
              (by positivity)
        _ = _ := rfl
    · exfalso; apply hF
      rw [mem_filter, mem_Icc]
      refine ⟨⟨hr1, Nat.le_floor h.1⟩, fun p hp ↦ ?_⟩
      have hp' := Nat.prime_of_mem_primeFactors hp
      exact Nat.mem_primeFactors.2 ⟨hp', h.2 p hp' (Nat.dvd_of_mem_primeFactors hp), by omega⟩
    · positivity
    · rfl
  refine (sum_le_sum hpt).trans ?_
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have hcard : ((moduliW Q).filter (· ∈ F)).card ≤ F.card := card_le_card (by
    intro r hr; exact (mem_filter.1 hr).2)
  have hc := h₃ k Y (by omega) hY
  have hYe : 1 ≤ Y ^ ε := Real.one_le_rpow hY hε.le
  have hke : 1 ≤ (k : ℝ) ^ ε := Real.one_le_rpow hk1 hε.le
  have e1 : (Y * k) ^ (3 * ε) = (Y * k) ^ ε * (Y * k) ^ ε * (Y * k) ^ ε := by
    rw [show 3 * ε = ε + ε + ε by ring, Real.rpow_add (by linarith), Real.rpow_add (by linarith)]
  have e2 : (Y * k) ^ ε = Y ^ ε * (k : ℝ) ^ ε := Real.mul_rpow (by linarith) (by linarith)
  have hYYk : Y ^ ε ≤ (Y * k) ^ ε := by rw [e2]; nlinarith
  calc (((moduliW Q).filter (· ∈ F)).card : ℝ) * (K₁ * (Y * k) ^ ε * (K₂ * Y ^ ε))
      ≤ (K₃ * Y ^ ε * (k : ℝ) ^ ε) * (K₁ * (Y * k) ^ ε * (K₂ * Y ^ ε)) := by
        gcongr
        exact (Nat.cast_le.2 hcard).trans hc
    _ = K₁ * K₂ * K₃ * ((Y ^ ε * (k : ℝ) ^ ε) * (Y * k) ^ ε * Y ^ ε) := by ring
    _ ≤ K₁ * K₂ * K₃ * ((Y * k) ^ ε * (Y * k) ^ ε * (Y * k) ^ ε) := by
        rw [← e2]; gcongr
    _ = _ := by rw [e1]

open scoped Classical in
/-- **Prop 5.3, the shifted integral is acceptable**: if `Δ(2^j, rk, U, N) ≤ D` for every
`k`-smooth `r ≤ Y`, every `2^j ≤ 2Y/r` and the heights `U ∈ {T/2, T, 2T}`, then
`|S'_{≤Y}| ≪_{w,ε} Q^ε Y^{2ε} (Yk)^{3ε} (kN)^{3ε} D ‖α‖²`. -/
theorem norm_smallShift_le (w : YWeight) {ε B : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hB : ∀ x, w.w x ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q T N Y D : ℝ) (k : ℕ) (α : ℕ × ℕ → ℂ), 1 ≤ k → 0 < T → 0 < Q →
      0 ≤ N → 1 ≤ Y → Y ≤ 2 * Q → 0 ≤ D →
      (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Y → (∀ p, p.Prime → p ∣ r → p ∣ k) →
        ∀ j : ℕ, (2 : ℝ) ^ j ≤ 2 * Y / r → ∀ U : ℝ, (U = T / 2 ∨ U = T ∨ U = 2 * T) →
          YoungBound allΘ (2 ^ j) (r * k) U N D) →
      ‖smallPart w Q T N Y k α (shiftF w Q ε k)‖ ≤
        C * Q ^ ε * Y ^ (2 * ε) * (Y * k) ^ (3 * ε) * ((k : ℝ) * N) ^ (3 * ε) * D *
          ∑ u ∈ pairs N, ‖α u‖ ^ 2 := by
  obtain ⟨Kκ, hKκ, hκ⟩ := norm_kappa_le hε hε1.le
  obtain ⟨K₃, hK₃, h₃⟩ := sum_sepCoeff_le hε
  obtain ⟨Kr, hKr, hr⟩ := sum_r_le hε hε1.le
  have hB0 : 0 ≤ B := (w.nonneg 0).trans (hB 0)
  set KΦ := ∫ y, ‖phiLine w ε y‖
  have hKΦ : 0 ≤ KΦ := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨1 / (2 * Real.pi) * KΦ * (Kr * (Kκ * B * (3 / 2 * K₃))), by positivity,
    fun Q T N Y D k α hk hT hQ hN hY hYQ hD0 hD ↦ ?_⟩
  have hY0 : 0 ≤ Y := by linarith
  set Hb := Kr * (Y * k) ^ (3 * ε) *
    (Kκ * Q ^ ε * Y ^ (2 * ε) * B * (3 / 2 * D * (K₃ * ((k : ℝ) * N) ^ (3 * ε) *
      ∑ u ∈ pairs N, ‖α u‖ ^ 2)))
  have hH : ∀ y, ‖shiftH w Q T N Y ε k α y‖ ≤ Hb := by
    intro y
    have hre : ε ≤ ((ε : ℂ) + y * Complex.I).re := by simp
    have h := norm_shiftH_le w (K := Kκ * Q ^ ε * Y ^ (2 * ε))
      (K₃ := K₃ * ((k : ℝ) * N) ^ (3 * ε)) hT hB hk hε hYQ hD0 α y
      (fun r c ↦ hκ Q Y k r y c hQ hY0) hD
      (by
        have := h₃ α k (by omega) N _ hre
        refine this.trans (le_of_eq ?_)
        ring)
    refine h.trans ?_
    rw [← sum_mul]
    have hc : 0 ≤ Kκ * Q ^ ε * Y ^ (2 * ε) * B * (3 / 2 * D * (K₃ * ((k : ℝ) * N) ^ (3 * ε) *
        ∑ u ∈ pairs N, ‖α u‖ ^ 2)) := by
      have h1 : 0 ≤ Y ^ (2 * ε) := Real.rpow_nonneg hY0 _
      have h2 : 0 ≤ ((k : ℝ) * N) ^ (3 * ε) := Real.rpow_nonneg (by positivity) _
      have h3 : 0 ≤ ∑ u ∈ pairs N, ‖α u‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
      have h4 : 0 ≤ Q ^ ε := Real.rpow_nonneg hQ.le _
      have h5 : 0 ≤ K₃ * ((k : ℝ) * N) ^ (3 * ε) * ∑ u ∈ pairs N, ‖α u‖ ^ 2 :=
        mul_nonneg (mul_nonneg hK₃.le h2) h3
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKκ h4) h1) hB0)
        (mul_nonneg (mul_nonneg (by norm_num) hD0) h5)
    calc (∑ r ∈ moduliW Q, if (r : ℝ) ≤ Y ∧ ∀ p, p.Prime → p ∣ r → p ∣ k then
          ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * (Nat.clog 2 ⌊Y / r⌋₊ + 1 : ℕ) else 0) *
          (Kκ * Q ^ ε * Y ^ (2 * ε) * B * (3 / 2 * D * (K₃ * ((k : ℝ) * N) ^ (3 * ε) *
            ∑ u ∈ pairs N, ‖α u‖ ^ 2)))
        ≤ Kr * (Y * k) ^ (3 * ε) * (Kκ * Q ^ ε * Y ^ (2 * ε) * B * (3 / 2 * D *
            (K₃ * ((k : ℝ) * N) ^ (3 * ε) * ∑ u ∈ pairs N, ‖α u‖ ^ 2))) :=
          mul_le_mul_of_nonneg_right (hr Q Y k hk hY) hc
      _ = Hb := rfl
  rw [smallShift_eq w hk hQ hε hε1 α, norm_mul]
  have hI : ‖∫ y, phiLine w ε y * shiftH w Q T N Y ε k α y‖ ≤ KΦ * Hb := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ((integrable_phiLine w hε hε1).norm.mul_const Hb)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hH y) (norm_nonneg _)
  have h2π : ‖(1 : ℂ) / (2 * Real.pi)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Complex.norm_two, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [h2π]
  calc 1 / (2 * Real.pi) * ‖∫ y, phiLine w ε y * shiftH w Q T N Y ε k α y‖
      ≤ 1 / (2 * Real.pi) * (KΦ * Hb) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by simp only [Hb]; ring

end Young.Hybrid
