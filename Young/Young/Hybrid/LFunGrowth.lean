/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.LFunEq
import Young.Hybrid.ZSeries

/-!
# Polynomial growth of Dirichlet series with periodic coefficients (Theorem 1.5, stage B)

Let `f : ℕ → ℂ` be `N`-periodic with `Σ_{k=1}^N f(k) = 0`. Write `S(n) = Σ_{k ≤ n} f(k)`,
`c₀ = (1/N) Σ_{j=1}^N S(j)` and `T(n) = Σ_{j ≤ n} (S(j) - c₀)`. Both `S` and `T` are periodic,
hence bounded. Summing by parts twice,
`Σ f(n) n^{-s} = c₀ + Σ_n T(n) (n^{-s} - 2(n+1)^{-s} + (n+2)^{-s})` for `Re s > 1`
(`LSeries_eq_c0_add`), and the right side is holomorphic on `Re s > -1`, where the second difference
is `≪ |s||s+1| n^{-Re s - 2}`. Hence the continuation is `≪ 1 + |s||s+1|` on `Re s ≥ -1/2`.
-/

open Finset Complex

namespace Young.Hybrid

section Periodic

variable {N : ℕ} (f : ℕ → ℂ)

/-- Sums over a window of length `N` of an `N`-periodic sequence do not depend on the window. -/
theorem window_sum {g : ℕ → ℂ} (hg : ∀ n, g (n + N) = g n) (n : ℕ) :
    ∑ k ∈ range N, g (n + k) = ∑ k ∈ range N, g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := sum_range_succ' (fun k ↦ g (n + k)) N
    have h2 := sum_range_succ (fun k ↦ g (n + k)) N
    simp only [add_zero] at h1
    rw [← ih]
    have e : ∀ k, n + 1 + k = n + (k + 1) := fun k ↦ by ring
    simp_rw [e]
    rw [hg n] at h2
    exact add_right_cancel (h1.symm.trans h2)

/-- `S(n) = Σ_{k=1}^n f(k)`. -/
def pS (n : ℕ) : ℂ := ∑ k ∈ range n, f (k + 1)

/-- `c₀ = (1/N) Σ_{j=1}^N S(j)`. -/
noncomputable def pc0 (N : ℕ) : ℂ := (∑ j ∈ range N, pS f (j + 1)) / N

/-- `T(n) = Σ_{j=1}^n (S(j) - c₀)`. -/
noncomputable def pT (N n : ℕ) : ℂ := ∑ j ∈ range n, (pS f (j + 1) - pc0 f N)

variable {f}

theorem pS_add (hf : ∀ n, f (n + N) = f n) (n : ℕ) :
    pS f (n + N) = pS f n + ∑ k ∈ range N, f (k + 1) := by
  unfold pS
  rw [sum_range_add]
  congr 1
  have := window_sum (g := fun k ↦ f (k + 1)) (fun n ↦ by
    show f (n + N + 1) = f (n + 1)
    rw [show n + N + 1 = n + 1 + N by ring, hf]) n
  simpa [add_assoc] using this

theorem pS_periodic (hf : ∀ n, f (n + N) = f n) (h0 : ∑ k ∈ range N, f (k + 1) = 0) (n : ℕ) :
    pS f (n + N) = pS f n := by
  rw [pS_add hf, h0, add_zero]

theorem pT_periodic (hN : 0 < N) (hf : ∀ n, f (n + N) = f n)
    (h0 : ∑ k ∈ range N, f (k + 1) = 0) (n : ℕ) : pT f N (n + N) = pT f N n := by
  unfold pT
  rw [sum_range_add]
  have hw := window_sum (g := fun j ↦ pS f (j + 1) - pc0 f N) (fun n ↦ by
    show pS f (n + N + 1) - _ = pS f (n + 1) - _
    rw [show n + N + 1 = n + 1 + N by ring, pS_periodic hf h0]) n
  have e : ∑ k ∈ range N, (pS f (n + k + 1) - pc0 f N) = 0 := by
    have : ∑ k ∈ range N, (pS f (n + k + 1) - pc0 f N) =
        ∑ k ∈ range N, (pS f (k + 1) - pc0 f N) := by simpa [add_assoc] using hw
    rw [this, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, pc0]
    have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp
    ring
  rw [e, add_zero]

/-- A periodic sequence is bounded. -/
theorem exists_bound_of_periodic {g : ℕ → ℂ} (hN : 0 < N) (hg : ∀ n, g (n + N) = g n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖g n‖ ≤ M := by
  have hmod : ∀ q a, g (a + N * q) = g a := by
    intro q; induction q with
    | zero => simp
    | succ q ih => intro a; rw [mul_add, mul_one, ← add_assoc, hg, ih]
  refine ⟨∑ j ∈ range N, ‖g j‖, sum_nonneg fun _ _ ↦ norm_nonneg _, fun n ↦ ?_⟩
  rw [← Nat.mod_add_div n N, hmod]
  exact single_le_sum (f := fun j ↦ ‖g j‖) (fun _ _ ↦ norm_nonneg _)
    (mem_range.mpr (Nat.mod_lt n hN))

end Periodic

/-! ### The second summation by parts -/

/-- `n^{-s}`. -/
noncomputable def npow (s : ℂ) (n : ℕ) : ℂ := (n : ℂ) ^ (-s)

/-- The second difference `n^{-s} - 2(n+1)^{-s} + (n+2)^{-s}`. -/
noncomputable def dd (s : ℂ) (n : ℕ) : ℂ := npow s n - 2 * npow s (n + 1) + npow s (n + 2)

theorem norm_npow (s : ℂ) (hs : s.re ≠ 0) (n : ℕ) : ‖npow s n‖ = (n : ℝ) ^ (-s.re) := by
  rw [npow, norm_natCast_cpow_of_re_ne_zero n (by simpa using hs), neg_re]

theorem summable_mul_npow {a : ℕ → ℂ} {M : ℝ} (hM : ∀ n, ‖a n‖ ≤ M) {s : ℂ} (hs : 1 < s.re)
    (j : ℕ) : Summable fun n ↦ a n * npow s (n + j) := by
  have hg : Summable fun n : ℕ ↦ M * (((n + j : ℕ) : ℝ) ^ (-s.re)) :=
    ((summable_nat_add_iff j).mpr (Real.summable_nat_rpow.mpr (by linarith))).mul_left M
  refine Summable.of_norm_bounded hg fun n ↦ ?_
  rw [norm_mul, norm_npow s (by linarith)]
  exact mul_le_mul_of_nonneg_right (hM n) (by positivity)

variable {f : ℕ → ℂ}

theorem pT_zero (N : ℕ) : pT f N 0 = 0 := by simp [pT]

theorem pT_succ (N n : ℕ) : pT f N (n + 1) = pT f N n + (pS f (n + 1) - pc0 f N) := by
  rw [pT, pT, sum_range_succ]

theorem pS_succ (n : ℕ) : pS f (n + 1) = pS f n + f (n + 1) := by
  simp [pS, sum_range_succ]

/-- `T'(m) = T(m - 1)` for `m ≥ 1` and `0` at `m = 0`. -/
noncomputable def pT' (f : ℕ → ℂ) (N : ℕ) : ℕ → ℂ
  | 0 => 0
  | m + 1 => pT f N m

theorem f_succ_eq (N m : ℕ) :
    f (m + 1) = pT f N (m + 1) - 2 * pT f N m + pT' f N m + (if m = 0 then pc0 f N else 0) := by
  rcases m with _ | k
  · simp [pT', pT_succ, pT_zero, pS]
  · simp only [pT', add_eq_zero, one_ne_zero, and_false, if_false, add_zero]
    have h1 := pT_succ (f := f) N (k + 1)
    have h2 := pT_succ (f := f) N k
    have h3 := pS_succ (f := f) (k + 1)
    linear_combination -h3 - h1 + h2

/-- **The second summation by parts**: if `f` and `T` are bounded and `Re s > 1`, then
`Σ f(n) n^{-s} = c₀ + Σ T(n) (n^{-s} - 2(n+1)^{-s} + (n+2)^{-s})`. -/
theorem LSeries_eq_c0_add {N : ℕ} {Mf MT : ℝ} (hf : ∀ n, ‖f n‖ ≤ Mf)
    (hT : ∀ n, ‖pT f N n‖ ≤ MT) {s : ℂ} (hs : 1 < s.re) :
    LSeries f s = pc0 f N + ∑' n, pT f N n * dd s n := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hs; norm_num at hs
  have hT' : ∀ m, ‖pT' f N m‖ ≤ MT := by
    intro m; rcases m with _ | k
    · simpa [pT'] using (norm_nonneg _).trans (hT 0)
    · exact hT k
  -- the `L`-series as a sum over `m + 1`
  have hsum : Summable (LSeries.term f s) := LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ hf n) hs
  have hL : LSeries f s = ∑' m, f (m + 1) * npow s (m + 1) := by
    rw [LSeries, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
    congr 1; ext m
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), npow, cpow_neg, div_eq_mul_inv]
  rw [hL]
  simp_rw [f_succ_eq (f := f) N]
  have sA := summable_mul_npow (a := fun m ↦ pT f N (m + 1)) (fun m ↦ hT (m + 1)) hs 1
  have sB := summable_mul_npow (a := fun m ↦ pT f N m) hT hs 1
  have sC := summable_mul_npow (a := fun m ↦ pT' f N m) hT' hs 1
  have sD : Summable fun m : ℕ ↦ (if m = 0 then pc0 f N else 0) * npow s (m + 1) := by
    refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    rw [Finset.mem_singleton] at hm; simp [hm]
  have e1 : ∀ m : ℕ, (pT f N (m + 1) - 2 * pT f N m + pT' f N m +
      (if m = 0 then pc0 f N else 0)) * npow s (m + 1) =
      pT f N (m + 1) * npow s (m + 1) - 2 * (pT f N m * npow s (m + 1)) +
        pT' f N m * npow s (m + 1) + (if m = 0 then pc0 f N else 0) * npow s (m + 1) := by
    intro m; ring
  simp_rw [e1]
  rw [((sA.sub (sB.mul_left 2)).add sC).tsum_add sD, (sA.sub (sB.mul_left 2)).tsum_add sC,
    sA.tsum_sub (sB.mul_left 2), tsum_mul_left]
  have hD : ∑' m : ℕ, (if m = 0 then pc0 f N else 0) * npow s (m + 1) = pc0 f N := by
    rw [tsum_eq_single 0 fun m hm ↦ by simp [hm]]
    simp [npow]
  -- shift the `C`-series
  have hC : ∑' m, pT' f N m * npow s (m + 1) = ∑' k, pT f N k * npow s (k + 2) := by
    rw [sC.tsum_eq_zero_add]
    simp [pT']
  -- shift the `A`-series
  have sA0 := summable_mul_npow (a := fun m ↦ pT f N m) hT hs 0
  simp only [add_zero] at sA0
  have hA : ∑' m, pT f N (m + 1) * npow s (m + 1) = ∑' n, pT f N n * npow s n := by
    rw [sA0.tsum_eq_zero_add]
    simp [pT_zero]
  rw [hD, hC, hA]
  have sC2 := summable_mul_npow (a := fun m ↦ pT f N m) hT hs 2
  have e2 : ∀ n, pT f N n * dd s n =
      pT f N n * npow s n - 2 * (pT f N n * npow s (n + 1)) + pT f N n * npow s (n + 2) := by
    intro n; simp only [dd]; ring
  simp_rw [e2]
  rw [(sA0.sub (sB.mul_left 2)).tsum_add sC2, sA0.tsum_sub (sB.mul_left 2), tsum_mul_left]
  ring

/-! ### The second difference is small -/

theorem hasDerivAt_rcpow (c : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x :=
  (Complex.hasStrictDerivAt_cpow_const (Or.inl (by simpa using hx))).hasDerivAt.comp_ofReal

/-- `|(a+1)^c - a^c| ≤ |c| a^{Re c - 1}` for `a > 0` and `Re c ≤ 1`. -/
theorem norm_rcpow_succ_sub_le (c : ℂ) (hc : c.re ≤ 1) {a : ℝ} (ha : 0 < a) :
    ‖((a + 1 : ℝ) : ℂ) ^ c - (a : ℂ) ^ c‖ ≤ ‖c‖ * a ^ (c.re - 1) := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := a) (b := a + 1)
    (f := fun y : ℝ ↦ (y : ℂ) ^ c) (f' := fun y ↦ c * (y : ℂ) ^ (c - 1)) (C := ‖c‖ * a ^ (c.re - 1))
    (fun x hx ↦ (hasDerivAt_rcpow c (ha.trans_le hx.1)).hasDerivWithinAt) (fun x hx ↦ ?_)
    (a + 1) ⟨by linarith, le_rfl⟩
  · simpa using h
  · have hx0 : 0 < x := ha.trans_le hx.1
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, sub_re, one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx.1 (by linarith))
      (norm_nonneg _)

/-- `|n^{-s} - 2(n+1)^{-s} + (n+2)^{-s}| ≤ |s||s+1| n^{-Re s - 2}` for `n ≥ 1`, `Re s ≥ -2`. -/
theorem norm_dd_le {s : ℂ} (hs : -2 ≤ s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖dd s n‖ ≤ ‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-s.re - 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set h : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)
  set h' : ℝ → ℂ := fun x ↦ -s * ((x : ℂ) ^ (-s - 1) - ((x + 1 : ℝ) : ℂ) ^ (-s - 1))
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt h (h' x) x := by
    intro x hx
    have h1 := hasDerivAt_rcpow (-s) hx
    have h2 := (hasDerivAt_rcpow (-s) (x := x + 1) (by linarith)).scomp x
      ((hasDerivAt_id' x).add_const 1)
    have := h1.sub h2
    convert this using 1
    · ext y; simp [h]
    · simp only [h', one_smul]; ring
  have hM := norm_image_sub_le_of_norm_deriv_le_segment' (a := n) (b := n + 1) (f := h) (f' := h')
    (C := ‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-s.re - 2))
    (fun x hx ↦ (hd x (hn0.trans_le hx.1)).hasDerivWithinAt) (fun x hx ↦ ?_) (n + 1)
    ⟨by linarith, le_rfl⟩
  · have e : dd s n = -(h ((n : ℝ) + 1) - h n) := by
      simp only [dd, npow, h]
      push_cast
      ring_nf
    rw [e, norm_neg]
    simpa using hM
  · have hx0 : 0 < x := hn0.trans_le hx.1
    simp only [h', norm_mul, norm_neg]
    have hb := norm_rcpow_succ_sub_le (-s - 1) (by simp; linarith) hx0
    rw [norm_sub_rev] at hb
    have e1 : ‖-s - 1‖ = ‖s + 1‖ := by rw [← norm_neg]; ring_nf
    have e2 : (-s - 1).re - 1 = -s.re - 2 := by simp; ring
    rw [e1, e2] at hb
    have hx' : x ^ (-s.re - 2) ≤ (n : ℝ) ^ (-s.re - 2) :=
      Real.rpow_le_rpow_of_nonpos hn0 hx.1 (by linarith)
    calc ‖s‖ * ‖(x : ℂ) ^ (-s - 1) - ((x + 1 : ℝ) : ℂ) ^ (-s - 1)‖
        ≤ ‖s‖ * (‖s + 1‖ * x ^ (-s.re - 2)) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ ≤ ‖s‖ * (‖s + 1‖ * (n : ℝ) ^ (-s.re - 2)) := by gcongr
      _ = _ := by ring

/-! ### The continuation and its growth -/

/-- The continuation `c₀ + Σ T(n) (n^{-s} - 2(n+1)^{-s} + (n+2)^{-s})`. -/
noncomputable def pG (f : ℕ → ℂ) (N : ℕ) (s : ℂ) : ℂ := pc0 f N + ∑' n, pT f N n * dd s n

theorem differentiable_dd_term (N n : ℕ) :
    Differentiable ℂ fun z ↦ pT f N n * dd z n := by
  rcases n with _ | m
  · simp only [pT_zero, zero_mul]; exact differentiable_const 0
  · intro z
    have hc : ∀ k : ℕ, ((k + 1 : ℕ) : ℂ) ≠ 0 := fun k ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    refine (differentiableAt_const _).mul ?_
    unfold dd npow
    refine ((differentiableAt_id.neg.const_cpow (Or.inl (hc m))).sub
      ((differentiableAt_id.neg.const_cpow (Or.inl (hc (m + 1)))).const_mul 2)).add
      (differentiableAt_id.neg.const_cpow (Or.inl (hc (m + 2))))

theorem norm_dd_term_le {N : ℕ} {MT : ℝ} (hT : ∀ n, ‖pT f N n‖ ≤ MT) {z : ℂ} {δ R : ℝ}
    (hδ : 0 < δ) (hz1 : -1 + δ ≤ z.re) (hzR : ‖z‖ ≤ R) (n : ℕ) :
    ‖pT f N n * dd z n‖ ≤ MT * (R * (R + 1)) * (n : ℝ) ^ (-1 - δ) := by
  have hMT : 0 ≤ MT := (norm_nonneg _).trans (hT 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pT_zero, Real.zero_rpow (show (-1 - δ : ℝ) ≠ 0 by linarith)]
  · rw [norm_mul]
    have hd := norm_dd_le (s := z) (by linarith) hn
    have h1 : ‖z + 1‖ ≤ R + 1 := (norm_add_le _ _).trans (by simp; linarith)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (n : ℝ) ^ (-z.re - 2) ≤ (n : ℝ) ^ (-1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc ‖pT f N n‖ * ‖dd z n‖ ≤ MT * (‖z‖ * ‖z + 1‖ * (n : ℝ) ^ (-z.re - 2)) :=
          mul_le_mul (hT n) hd (norm_nonneg _) hMT
      _ ≤ MT * (R * (R + 1) * (n : ℝ) ^ (-1 - δ)) := by
          have hR0 : 0 ≤ R := (norm_nonneg _).trans hzR
          exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hzR h1 (norm_nonneg _) hR0) h2
            (by positivity) (mul_nonneg hR0 (by linarith))) hMT
      _ = _ := by ring

theorem differentiableAt_pG {N : ℕ} {MT : ℝ} (hT : ∀ n, ‖pT f N n‖ ≤ MT) {s : ℂ}
    (hs : -1 < s.re) : DifferentiableAt ℂ (pG f N) s := by
  set δ := (s.re + 1) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  set R := ‖s‖ + 1
  set U : Set ℂ := {z | -1 + δ < z.re ∧ ‖z‖ < R}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨by simp only [δ]; linarith, by simp only [R]; linarith⟩
  have hu : Summable fun n : ℕ ↦ MT * (R * (R + 1)) * (n : ℝ) ^ (-1 - δ) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  have hD : DifferentiableOn ℂ (fun z ↦ ∑' n, pT f N n * dd z n) U :=
    differentiableOn_tsum_of_summable_norm hu
      (fun n ↦ (differentiable_dd_term N n).differentiableOn) hU
      (fun n z hz ↦ norm_dd_term_le hT hδ hz.1.le hz.2.le n)
  exact ((differentiableOn_const _).add hD).differentiableAt (hU.mem_nhds hsU)

/-- **Growth of Dirichlet series with periodic coefficients summing to zero**: if `f` is
`N`-periodic with `Σ_{k=1}^N f(k) = 0`, and `L` is holomorphic on `Re s > -1` and equals
`Σ f(n) n^{-s}` on `Re s > 1`, then `|L(s)| ≤ C (1 + |s|)²` on `Re s ≥ -1/2`. -/
theorem periodic_growth' {N : ℕ} (hN : 0 < N) (hf : ∀ n, f (n + N) = f n)
    (h0 : ∑ k ∈ range N, f (k + 1) = 0) {W : Set ℂ} (hWo : IsOpen W) (hWc : IsPreconnected W)
    (hWU : W ⊆ {s | -1 < s.re}) {z₀ : ℂ} (hz₀ : z₀ ∈ W) (hz₀1 : 1 < z₀.re) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L W) (hLS : ∀ s : ℂ, 1 < s.re → L s = LSeries f s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ W, -1 / 2 ≤ s.re → ‖L s‖ ≤ C * (1 + ‖s‖) ^ 2 := by
  obtain ⟨Mf, -, hMf⟩ := exists_bound_of_periodic hN hf
  obtain ⟨MT, hMT0, hMT⟩ := exists_bound_of_periodic hN (pT_periodic hN hf h0)
  -- `L = pG` on `W`
  have hEq : Set.EqOn L (pG f N) W := by
    have hA : AnalyticOnNhd ℂ L W := hL.analyticOnNhd hWo
    have hDG : DifferentiableOn ℂ (pG f N) W := fun z hz ↦
      (differentiableAt_pG hMT (hWU hz)).differentiableWithinAt
    have hB : AnalyticOnNhd ℂ (pG f N) W := hDG.analyticOnNhd hWo
    have hev : L =ᶠ[nhds z₀] pG f N := by
      have hV : {z : ℂ | 1 < z.re} ∈ nhds z₀ :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀1
      filter_upwards [hV] with z hz
      rw [hLS z hz, pG, LSeries_eq_c0_add hMf hMT hz]
    exact hA.eqOn_of_preconnected_of_eventuallyEq hB hWc hz₀ hev
  -- the bound
  set Z := ∑' n : ℕ, (n : ℝ) ^ (-1 - (1 / 4 : ℝ))
  have hZs : Summable fun n : ℕ ↦ (n : ℝ) ^ (-1 - (1 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hZ : 0 ≤ Z := tsum_nonneg fun n ↦ by positivity
  refine ⟨‖pc0 f N‖ + MT * Z, by positivity, fun s hsW hs ↦ ?_⟩
  rw [hEq hsW, pG]
  have hR := norm_dd_term_le (f := f) hMT (z := s) (δ := 1 / 4) (R := ‖s‖) (by norm_num)
    (by linarith) le_rfl
  have hsum : Summable fun n ↦ ‖pT f N n * dd s n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hR (hZs.mul_left _)
  have ht : ‖∑' n, pT f N n * dd s n‖ ≤ MT * (‖s‖ * (‖s‖ + 1)) * Z := by
    refine (norm_tsum_le_tsum_norm hsum).trans ?_
    rw [← tsum_mul_left]
    exact hsum.tsum_le_tsum hR (hZs.mul_left _)
  have hs1 : 1 ≤ (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]
  have hs2 : ‖s‖ * (‖s‖ + 1) ≤ (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]
  calc ‖pc0 f N + ∑' n, pT f N n * dd s n‖ ≤ ‖pc0 f N‖ + MT * (‖s‖ * (‖s‖ + 1)) * Z :=
        (norm_add_le _ _).trans (add_le_add le_rfl ht)
    _ ≤ ‖pc0 f N‖ * (1 + ‖s‖) ^ 2 + MT * (1 + ‖s‖) ^ 2 * Z := by
        gcongr
        · exact le_mul_of_one_le_right (norm_nonneg _) hs1
    _ = (‖pc0 f N‖ + MT * Z) * (1 + ‖s‖) ^ 2 := by ring

theorem periodic_growth {N : ℕ} (hN : 0 < N) (hf : ∀ n, f (n + N) = f n)
    (h0 : ∑ k ∈ range N, f (k + 1) = 0) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L {s | -1 < s.re}) (hLS : ∀ s : ℂ, 1 < s.re → L s = LSeries f s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → ‖L s‖ ≤ C * (1 + ‖s‖) ^ 2 := by
  obtain ⟨C, hC, h⟩ := periodic_growth' hN hf h0 (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt (-1)).isPreconnected subset_rfl (z₀ := 2) (by simp; norm_num)
    (by norm_num) hL hLS
  exact ⟨C, hC, fun s hs ↦ h s (by simp; linarith) hs⟩

/-! ### Dirichlet `L`-functions -/

theorem sum_range_zmod {N : ℕ} [NeZero N] (g : ZMod N → ℂ) :
    ∑ k ∈ range N, g (k : ZMod N) = ∑ a : ZMod N, g a := by
  refine Finset.sum_bij (fun k _ ↦ (k : ZMod N)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    have := congrArg ZMod.val hab
    rwa [ZMod.val_cast_of_lt (mem_range.mp ha), ZMod.val_cast_of_lt (mem_range.mp hb)] at this
  · intro a _
    exact ⟨a.val, mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
  · intro _ _; rfl

/-- **Polynomial growth of `L(s, χ)`** for `χ ≠ 1`: `|L(s, χ)| ≤ C (1 + |s|)²` on `Re s ≥ -1/2`. -/
theorem LFunction_growth {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → ‖DirichletCharacter.LFunction χ s‖ ≤ C * (1 + ‖s‖) ^ 2 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hf : ∀ n : ℕ, χ ((n + N : ℕ) : ZMod N) = χ (n : ZMod N) := fun n ↦ by simp
  have h0 : ∑ k ∈ range N, χ ((k + 1 : ℕ) : ZMod N) = 0 := by
    have hw := window_sum (g := fun k : ℕ ↦ χ (k : ZMod N)) hf 1
    simp only [add_comm 1] at hw
    rw [hw, sum_range_zmod (fun a ↦ χ a), MulChar.sum_eq_zero_of_ne_one hχ]
  refine periodic_growth (f := fun n : ℕ ↦ χ (n : ZMod N)) hN hf h0
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn fun s hs ↦ ?_
  exact DirichletCharacter.LFunction_eq_LSeries χ hs

/-! ### The Riemann zeta function, through `η(s) = (1 - 2^{1-s}) ζ(s)` -/

/-- The coefficients `(-1)^{n+1}` of `η`. -/
def etaF (n : ℕ) : ℂ := (-1) ^ (n + 1)

theorem LSeries_etaF {s : ℂ} (hs : 1 < s.re) :
    LSeries etaF s = (1 - 2 ^ (1 - s)) * riemannZeta s := by
  have h1 : Summable (LSeries.term (fun _ ↦ (1 : ℂ)) s) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ by simp) hs
  have hE := h1.comp_injective (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0))
  have hO := h1.comp_injective (fun a b h ↦ by simpa using h :
    Function.Injective fun k : ℕ ↦ 2 * k + 1)
  have he : Summable (LSeries.term etaF s) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ by simp [etaF]) hs
  have heE := he.comp_injective (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0))
  have heO := he.comp_injective (fun a b h ↦ by simpa using h :
    Function.Injective fun k : ℕ ↦ 2 * k + 1)
  set E := ∑' k, LSeries.term (fun _ ↦ (1 : ℂ)) s (2 * k)
  set O := ∑' k, LSeries.term (fun _ ↦ (1 : ℂ)) s (2 * k + 1)
  have hz : riemannZeta s = E + O := by
    rw [← LSeries_one_eq_riemannZeta hs, LSeries]
    exact (tsum_even_add_odd hE hO).symm
  have hEz : E = 2 ^ (-s) * riemannZeta s := by
    rw [← LSeries_one_eq_riemannZeta hs, LSeries, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero hk.ne']
      rw [Nat.cast_mul, natCast_mul_natCast_cpow 2 k s, cpow_neg]
      have h2 : ((2 : ℕ) : ℂ) ^ s ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; norm_num
      have hk' : (k : ℂ) ^ s ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; exact fun h ↦ hk.ne' (by exact_mod_cast h.1)
      simp only [Pi.one_apply]
      push_cast at h2 ⊢
      field_simp
  have hη : LSeries etaF s = -E + O := by
    rw [LSeries, ← tsum_even_add_odd heE heO, ← tsum_neg]
    refine congrArg₂ (· + ·) (tsum_congr fun k ↦ ?_) (tsum_congr fun k ↦ ?_)
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero (by omega)]
        simp [etaF, pow_succ, pow_mul]
        ring
    · rw [LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero (by omega)]
      simp [etaF, pow_succ, pow_mul]
  have h2 : (2 : ℂ) ^ (1 - s) = 2 * 2 ^ (-s) := by
    rw [sub_eq_add_neg, cpow_add _ _ two_ne_zero, cpow_one]
  rw [hη, h2]
  linear_combination -hz - 2 * hEz

/-- The slit domain `{Re s > -1} \ [1, ∞)`, star-shaped about `0`. -/
def slitW : Set ℂ := {s | -1 < s.re} \ {s | s.im = 0 ∧ 1 ≤ s.re}

theorem isOpen_slitW : IsOpen slitW :=
  (isOpen_lt continuous_const Complex.continuous_re).sdiff
    ((isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re))

theorem isPreconnected_slitW : IsPreconnected slitW := by
  have h0 : (0 : ℂ) ∈ slitW := ⟨by simp, by simp⟩
  refine (StarConvex.isPathConnected (a := 0) ?_ h0).isConnected.isPreconnected
  intro z hz a b ha hb hab
  simp only [smul_zero, zero_add]
  obtain ⟨hz1, hz2⟩ := hz
  simp only [Set.mem_setOf_eq, not_and, not_le] at hz1 hz2
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_setOf_eq, Complex.real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have hb1 : b ≤ 1 := by linarith
    rcases le_or_gt 0 z.re with h | h
    · nlinarith
    · nlinarith
  · simp only [Set.mem_setOf_eq, Complex.real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      mul_im, add_zero, not_and, not_le]
    intro him
    rcases mul_eq_zero.mp him with h | h
    · rw [h]; norm_num
    · have := hz2 h
      nlinarith

/-- **Polynomial growth of `ζ`**: `|ζ(s)| ≤ C (1 + |s|)² + 1/|s - 1|` on `Re s ≥ -1/2`, `s ≠ 1`. -/
theorem zeta_growth :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s ≠ 1 →
      ‖riemannZeta s‖ ≤ C * (1 + ‖s‖) ^ 2 + ‖s - 1‖⁻¹ := by
  have hf : ∀ n, etaF (n + 2) = etaF n := fun n ↦ by simp [etaF, pow_succ]
  have h0 : ∑ k ∈ range 2, etaF (k + 1) = 0 := by simp [etaF, sum_range_succ]; norm_num
  have hW : slitW ⊆ {s | -1 < s.re} := fun s hs ↦ hs.1
  have hz₀ : (2 + I : ℂ) ∈ slitW := ⟨by simp; norm_num, by simp⟩
  have hne : ∀ s ∈ slitW, s ≠ 1 := fun s hs h ↦ hs.2 ⟨by simp [h], by simp [h]⟩
  have hL : DifferentiableOn ℂ (fun s ↦ (1 - 2 ^ (1 - s)) * riemannZeta s) slitW := by
    intro s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    exact ((differentiableAt_const _).sub ((differentiableAt_const _).sub differentiableAt_id
      |>.const_cpow (Or.inl two_ne_zero))).mul (differentiableAt_riemannZeta (hne s hs))
  obtain ⟨C₁, hC₁, hb⟩ := periodic_growth' (f := etaF) (N := 2) two_pos hf h0 isOpen_slitW
    isPreconnected_slitW hW hz₀ (by norm_num) hL fun s hs ↦ (LSeries_etaF hs).symm
  refine ⟨3 * C₁ + 2, by positivity, fun s hs hs1 ↦ ?_⟩
  rcases le_or_gt s.re (1 / 2) with hre | hre
  · have hsW : s ∈ slitW := ⟨by simp; linarith, fun h ↦ by linarith [h.2]⟩
    have hb' := hb s hsW hs
    -- `|1 - 2^{1-s}| ≥ √2 - 1 ≥ 1/3`
    have hpow : ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - s.re) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos two_pos]; simp
    have h2 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 - s.re) := by
      have : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 - s.re) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      refine le_trans ?_ this
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hlow : (1 / 3 : ℝ) ≤ ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
      have := norm_sub_norm_le ((2 : ℂ) ^ (1 - s)) 1
      rw [norm_one, hpow, norm_sub_rev] at this
      linarith
    rw [norm_mul] at hb'
    have hz : ‖riemannZeta s‖ ≤ 3 * (C₁ * (1 + ‖s‖) ^ 2) := by
      have := mul_le_mul_of_nonneg_right hlow (norm_nonneg (riemannZeta s))
      linarith
    have : 0 ≤ ‖s - 1‖⁻¹ := by positivity
    nlinarith [sq_nonneg (1 + ‖s‖)]
  · have hz := norm_riemannZeta_le (ε := 1 / 2) (by norm_num) hre.le hs1
    have hs2 : 1 + ‖s‖ / (1 / 2) ≤ 2 * (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]
    have : 0 ≤ C₁ * (1 + ‖s‖) ^ 2 := by positivity
    nlinarith

/-- **Growth of the trivial-character `L`-function** mod `N` on `Re s ≥ -1/2`, `s ≠ 1`. -/
theorem LFunctionTrivChar_growth (N : ℕ) [NeZero N] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s ≠ 1 →
      ‖DirichletCharacter.LFunctionTrivChar N s‖ ≤ C * ((1 + ‖s‖) ^ 2 + ‖s - 1‖⁻¹) := by
  obtain ⟨C, hC, hz⟩ := zeta_growth
  set P : ℝ := ∏ p ∈ N.primeFactors, (1 + (p : ℝ))
  have hP : 0 ≤ P := prod_nonneg fun p _ ↦ by positivity
  refine ⟨P * (C + 1), by positivity, fun s hs hs1 ↦ ?_⟩
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1, norm_mul]
  have hprod : ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ P := by
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun p hp ↦ ?_)
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    have hp0 : (0 : ℝ) < p := by linarith
    have : ‖(p : ℂ) ^ (-s)‖ ≤ p := by
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast, norm_cpow_eq_rpow_re_of_pos hp0]
      calc (p : ℝ) ^ (-s).re ≤ (p : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hp1 (by simp; linarith)
        _ = p := Real.rpow_one _
    calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ 1 + p := by rw [norm_one]; linarith
  have hzs := hz s hs hs1
  have h1 : 0 ≤ (1 + ‖s‖) ^ 2 := by positivity
  have h2 : 0 ≤ ‖s - 1‖⁻¹ := by positivity
  have hz' : ‖riemannZeta s‖ ≤ (C + 1) * ((1 + ‖s‖) ^ 2 + ‖s - 1‖⁻¹) := by nlinarith
  calc _ ≤ P * ((C + 1) * ((1 + ‖s‖) ^ 2 + ‖s - 1‖⁻¹)) :=
        mul_le_mul hprod hz' (norm_nonneg _) hP
    _ = _ := by ring

end Young.Hybrid
