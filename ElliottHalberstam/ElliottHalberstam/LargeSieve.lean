import Mathlib

/-!
# The large sieve inequality

Let `α_r` be real numbers that are `δ`-separated modulo `1`: `‖α_r − α_s‖ ≥ δ` for `r ≠ s`, where
`‖x‖` is the distance from `x` to the nearest integer (`distInt`). Then for all complex `a_n`,

`∑_r |∑_{n < N} a_n e((M + n) α_r)|² ≤ (4 N + 5/δ + 4) ∑_{n < N} |a_n|²`,  `e(x) = exp(2πix)`

(`largeSieve`). The constant is not the optimal `N + 1/δ − 1`, but it is of the right order
`N + 1/δ`, which is all that the Bombieri–Vinogradov theorem needs.

The proof is elementary (finite sums only):

* by duality (`duality`) it is enough to bound `∑_n |∑_r b_r e(n α_r)|²`;
* that sum over a window of `H` consecutive `n` is at most `1/H` times the sum of
  `|F(c + k + l)|²` over `k, l < 2H` (`window_le`), and the latter equals
  `∑_{r,s} b_r \bar b_s e(c(α_r − α_s)) D(α_r − α_s)²` with the Dirichlet kernel
  `D(β) = ∑_{k < 2H} e(kβ)` (`sum_sum_normSq_eq`);
* `|D(β)| ≤ 1/(2‖β‖)` (`norm_dirichlet_mul_le`), and `∑_{s ≠ r} 1/(4‖α_s − α_r‖²) ≤ 1/δ²`
  because each shell `jδ ≤ ‖α_s − α_r‖ < (j+1)δ` contains at most two points
  (`sum_spaced_le`).
-/

open Finset

namespace ElliottHalberstam

/-! ### The exponential `e(x)` and the distance to the nearest integer -/

/-- `e(x) = exp(2πix)`. -/
noncomputable def eC (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

theorem eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  rw [eC, eC, eC, ← Complex.exp_add]; congr 1; push_cast; ring

theorem eC_zero : eC 0 = 1 := by simp [eC]

theorem norm_eC (x : ℝ) : ‖eC x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem eC_intCast (n : ℤ) : eC n = 1 := by
  rw [eC, ← Complex.exp_int_mul_two_pi_mul_I n]; congr 1; push_cast; ring

theorem eC_neg (x : ℝ) : eC (-x) = (starRingEnd ℂ) (eC x) := by
  rw [eC, eC, ← Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

theorem eC_nat_mul (k : ℕ) (x : ℝ) : eC (k * x) = eC x ^ k := by
  induction k with
  | zero => simp [eC_zero]
  | succ k ih => rw [pow_succ, ← ih, ← eC_add]; congr 1; push_cast; ring

/-- The distance from `x` to the nearest integer. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - round x|

theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

theorem distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

theorem distInt_le_abs_sub_intCast (x : ℝ) (z : ℤ) : distInt x ≤ |x - z| := round_le x z

/-- `|e(x) − 1| ≥ 4 ‖x‖`. -/
theorem four_mul_distInt_le (x : ℝ) : 4 * distInt x ≤ ‖eC x - 1‖ := by
  set t := x - round x with ht
  have hx : eC x = eC t := by
    have h : eC x = eC (t + (round x : ℤ)) := by congr 1; rw [ht]; ring
    rw [h, eC_add, eC_intCast, mul_one]
  rw [hx, distInt]
  have h1 : ‖eC t - 1‖ = ‖2 * Real.sin ((2 * Real.pi * t) / 2)‖ := by
    rw [eC, mul_comm]; exact Complex.norm_exp_I_mul_ofReal_sub_one _
  have hπ := Real.pi_pos
  have habs : |t| ≤ 1 / 2 := abs_sub_round x
  have h2 : 2 / Real.pi * (Real.pi * |t|) ≤ Real.sin (Real.pi * |t|) :=
    Real.mul_le_sin (by positivity) (by nlinarith)
  have h2' : 2 * |t| ≤ Real.sin (Real.pi * |t|) := by
    have e : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp
    rwa [e] at h2
  have h3 : |Real.sin ((2 * Real.pi * t) / 2)| = Real.sin (Real.pi * |t|) := by
    have e : (2 * Real.pi * t) / 2 = Real.pi * t := by ring
    rw [e]
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by rw [abs_of_nonneg h] at habs; nlinarith))
    · rw [abs_of_nonpos h, mul_neg, Real.sin_neg]
      rw [abs_of_nonpos h] at habs
      have : 0 ≤ Real.sin (Real.pi * (-t)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
      rw [mul_neg, Real.sin_neg] at this
      exact abs_of_nonpos (by linarith)
  rw [h1, Real.norm_eq_abs, abs_mul, abs_two, h3]
  linarith

/-- The Dirichlet kernel: `|∑_{k < K} e(kβ)| · 2‖β‖ ≤ 1`. -/
theorem norm_dirichlet_mul_le (K : ℕ) (β : ℝ) :
    ‖∑ k ∈ range K, eC (k * β)‖ * (2 * distInt β) ≤ 1 := by
  have h1 : (∑ k ∈ range K, eC (k * β)) * (eC β - 1) = eC β ^ K - 1 := by
    simp_rw [eC_nat_mul]; exact geom_sum_mul _ _
  have h2 : ‖eC β ^ K - 1‖ ≤ 2 := by
    calc ‖eC β ^ K - 1‖ ≤ ‖eC β ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_eC]; norm_num
  have h3 := four_mul_distInt_le β
  have h4 : ‖∑ k ∈ range K, eC (k * β)‖ * ‖eC β - 1‖ ≤ 2 := by
    rw [← norm_mul, h1]; exact h2
  nlinarith [norm_nonneg (∑ k ∈ range K, eC (k * β)), distInt_nonneg β]

theorem norm_dirichlet_sq_le (K : ℕ) {β : ℝ} (hβ : 0 < distInt β) :
    ‖∑ k ∈ range K, eC (k * β)‖ ^ 2 ≤ 1 / (4 * distInt β ^ 2) := by
  have h := norm_dirichlet_mul_le K β
  have h0 := norm_nonneg (∑ k ∈ range K, eC (k * β))
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg h0 hβ.le]

theorem dirichlet_neg (K : ℕ) (β : ℝ) :
    ‖∑ k ∈ range K, eC (k * (-β))‖ = ‖∑ k ∈ range K, eC (k * β)‖ := by
  have : ∑ k ∈ range K, eC (k * (-β)) = (starRingEnd ℂ) (∑ k ∈ range K, eC (k * β)) := by
    rw [map_sum]; exact sum_congr rfl fun k _ ↦ by rw [mul_neg, eC_neg]
  rw [this, RCLike.norm_conj]

/-! ### Well-spaced points -/

theorem sum_inv_sq_le_two (J : ℕ) : ∑ j ∈ Icc 1 J, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  have key : ∀ J : ℕ, 1 ≤ J → ∑ j ∈ Icc 1 J, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 - 1 / J := by
    intro J hJ
    induction J, hJ using Nat.le_induction with
    | base => norm_num
    | succ J hJ ih =>
      rw [sum_Icc_succ_top (by omega)]
      have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
      have h1 : (1 : ℝ) / ((J + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / J - 1 / ((J + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ hJ0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have := key J hJ
  have : (0 : ℝ) ≤ 1 / J := by positivity
  linarith

/-- If the `α_r` are `δ`-separated mod `1`, then `∑_{s ≠ r} 1/(4‖α_s − α_r‖²) ≤ 1/δ²`. -/
theorem sum_spaced_le {ι : Type*} [DecidableEq ι] (α : ι → ℝ) (s : Finset ι) {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (α r - α r')) (r : ι)
    (hr : r ∈ s) :
    ∑ r' ∈ s.erase r, 1 / (4 * distInt (α r' - α r) ^ 2) ≤ 1 / δ ^ 2 := by
  set t : ι → ℝ := fun r' ↦ (α r' - α r) - round (α r' - α r) with ht
  set j : ι → ℕ := fun r' ↦ ⌊distInt (α r' - α r) / δ⌋₊ with hj
  set J : ℕ := ⌊1 / δ⌋₊ with hJ
  have hd : ∀ r' ∈ s.erase r, δ ≤ distInt (α r' - α r) := fun r' hr' ↦
    hsep r' (mem_of_mem_erase hr') r hr (ne_of_mem_erase hr')
  have hj1 : ∀ r' ∈ s.erase r, 1 ≤ j r' := fun r' hr' ↦
    Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hδ]; linarith [hd r' hr'])
  have hjle : ∀ r', (j r' : ℝ) * δ ≤ distInt (α r' - α r) := fun r' ↦ by
    have := Nat.floor_le (div_nonneg (distInt_nonneg (α r' - α r)) hδ.le)
    rwa [le_div_iff₀ hδ] at this
  have hjlt : ∀ r', distInt (α r' - α r) < ((j r' : ℝ) + 1) * δ := fun r' ↦ by
    have := Nat.lt_floor_add_one (distInt (α r' - α r) / δ)
    rwa [div_lt_iff₀ hδ] at this
  have hjJ : ∀ r', j r' ≤ J := fun r' ↦ Nat.floor_le_floor (by
    rw [div_le_div_iff_of_pos_right hδ]; linarith [distInt_le_half (α r' - α r)])
  set φ : ι → ℕ × Bool := fun r' ↦ (j r', decide (0 ≤ t r')) with hφ
  have hinj : Set.InjOn φ (s.erase r : Finset ι) := by
    intro r' hr' r'' hr'' h
    rw [mem_coe] at hr' hr''
    simp only [hφ, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨hjj, hsign⟩ := h
    by_contra hne
    have h1 := hsep r' (mem_of_mem_erase hr') r'' (mem_of_mem_erase hr'') hne
    have h2 := distInt_le_abs_sub_intCast (α r' - α r'')
      (round (α r' - α r) - round (α r'' - α r))
    have e : α r' - α r'' - ((round (α r' - α r) - round (α r'' - α r) : ℤ) : ℝ) =
        t r' - t r'' := by simp only [ht]; push_cast; ring
    rw [e] at h2
    have a1 := hjle r'
    have a2 := hjlt r'
    have b1 := hjle r''
    have b2 := hjlt r''
    have hjj' : (j r' : ℝ) = j r'' := by exact_mod_cast hjj
    rw [hjj'] at a1 a2
    have d1 : distInt (α r' - α r) = |t r'| := rfl
    have d2 : distInt (α r'' - α r) = |t r''| := rfl
    rw [d1] at a1 a2
    rw [d2] at b1 b2
    have hlt : |t r' - t r''| < δ := by
      by_cases hs : 0 ≤ t r'
      · have hs' := hsign.1 hs
        rw [abs_of_nonneg hs] at a1 a2
        rw [abs_of_nonneg hs'] at b1 b2
        rw [abs_sub_lt_iff]; constructor <;> linarith
      · have hs' : ¬ 0 ≤ t r'' := fun h ↦ hs (hsign.2 h)
        rw [abs_of_neg (not_le.1 hs)] at a1 a2
        rw [abs_of_neg (not_le.1 hs')] at b1 b2
        rw [abs_sub_lt_iff]; constructor <;> linarith
    linarith
  calc ∑ r' ∈ s.erase r, 1 / (4 * distInt (α r' - α r) ^ 2)
      ≤ ∑ r' ∈ s.erase r, 1 / (4 * ((j r' : ℝ) * δ) ^ 2) := by
        refine sum_le_sum fun r' hr' ↦ ?_
        have hj1' : (1 : ℝ) ≤ j r' := by exact_mod_cast hj1 r' hr'
        have hpos : 0 < (j r' : ℝ) * δ := by positivity
        have := hjle r'
        exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    _ = ∑ p ∈ (s.erase r).image φ, 1 / (4 * ((p.1 : ℝ) * δ) ^ 2) :=
        (sum_image (f := fun p : ℕ × Bool ↦ 1 / (4 * ((p.1 : ℝ) * δ) ^ 2)) hinj).symm
    _ ≤ ∑ p ∈ Icc 1 J ×ˢ (univ : Finset Bool), 1 / (4 * ((p.1 : ℝ) * δ) ^ 2) := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun _ _ _ ↦ by positivity
        obtain ⟨r', hr', rfl⟩ := mem_image.1 hp
        exact mem_product.2 ⟨mem_Icc.2 ⟨hj1 r' hr', hjJ r'⟩, mem_univ _⟩
    _ = 1 / (2 * δ ^ 2) * ∑ j ∈ Icc 1 J, (1 : ℝ) / (j : ℝ) ^ 2 := by
        rw [sum_product, mul_sum]
        refine sum_congr rfl fun j hj ↦ ?_
        have hj0 : (0 : ℝ) < j := by exact_mod_cast (mem_Icc.1 hj).1
        simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
        field_simp
        ring
    _ ≤ 1 / (2 * δ ^ 2) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two J) (by positivity)
    _ = 1 / δ ^ 2 := by field_simp

/-! ### Duality -/

/-- The duality principle for a finite matrix `c`: a bound for `b ↦ ∑_n |∑_r b_r c_{rn}|²`
gives the same bound for `a ↦ ∑_r |∑_n a_n c_{rn}|²`. -/
theorem duality {ι κ : Type*} (s : Finset ι) (t : Finset κ) (c : ι → κ → ℂ) {D : ℝ}
    (hD : 0 ≤ D)
    (h : ∀ b : ι → ℂ, ∑ n ∈ t, ‖∑ r ∈ s, b r * c r n‖ ^ 2 ≤ D * ∑ r ∈ s, ‖b r‖ ^ 2)
    (a : κ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ t, a n * c r n‖ ^ 2 ≤ D * ∑ n ∈ t, ‖a n‖ ^ 2 := by
  set S : ι → ℂ := fun r ↦ ∑ n ∈ t, a n * c r n with hS
  set b : ι → ℂ := fun r ↦ (starRingEnd ℂ) (S r) with hb
  set T : κ → ℂ := fun n ↦ ∑ r ∈ s, b r * c r n with hT
  set X : ℝ := ∑ r ∈ s, ‖S r‖ ^ 2 with hX
  set Aa : ℝ := ∑ n ∈ t, ‖a n‖ ^ 2 with hAa
  have hX0 : 0 ≤ X := sum_nonneg fun _ _ ↦ by positivity
  have hA0 : 0 ≤ Aa := sum_nonneg fun _ _ ↦ by positivity
  have hbn : ∑ r ∈ s, ‖b r‖ ^ 2 = X := by
    rw [hX]; exact sum_congr rfl fun r _ ↦ by rw [hb]; simp only [RCLike.norm_conj]
  have e1 : (X : ℂ) = ∑ n ∈ t, a n * T n := by
    calc (X : ℂ) = ∑ r ∈ s, b r * S r := by
          rw [hX, Complex.ofReal_sum]
          refine sum_congr rfl fun r _ ↦ ?_
          rw [hb]; simp only
          rw [mul_comm, Complex.mul_conj']; push_cast; rfl
      _ = ∑ r ∈ s, ∑ n ∈ t, a n * (b r * c r n) := by
          refine sum_congr rfl fun r _ ↦ ?_
          rw [hS]; simp only
          rw [mul_sum]; exact sum_congr rfl fun n _ ↦ by ring
      _ = ∑ n ∈ t, ∑ r ∈ s, a n * (b r * c r n) := sum_comm
      _ = ∑ n ∈ t, a n * T n := by simp only [hT, mul_sum]
  have e2 : X ≤ ∑ n ∈ t, ‖a n‖ * ‖T n‖ := by
    have hXn : X = ‖(X : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hX0]
    rw [hXn, e1]
    exact (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ (norm_mul _ _).le)
  have e3 : (∑ n ∈ t, ‖a n‖ * ‖T n‖) ^ 2 ≤ Aa * ∑ n ∈ t, ‖T n‖ ^ 2 :=
    sum_mul_sq_le_sq_mul_sq t _ _
  have e4 : ∑ n ∈ t, ‖T n‖ ^ 2 ≤ D * X := by rw [← hbn]; exact h b
  have e5 : X ^ 2 ≤ Aa * (D * X) :=
    calc X ^ 2 ≤ (∑ n ∈ t, ‖a n‖ * ‖T n‖) ^ 2 := pow_le_pow_left₀ hX0 e2 2
      _ ≤ Aa * ∑ n ∈ t, ‖T n‖ ^ 2 := e3
      _ ≤ Aa * (D * X) := mul_le_mul_of_nonneg_left e4 hA0
  rcases eq_or_lt_of_le hX0 with h0 | hpos
  · rw [← h0]; positivity
  · by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc hpos]

/-! ### The dual inequality -/

/-- A window of `H` consecutive values is covered `H` times by the sums `k + l`, `k, l < 2H`. -/
theorem window_le (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (H : ℕ) :
    H * ∑ t ∈ Ico H (2 * H), g t ≤ ∑ k ∈ range (2 * H), ∑ l ∈ range (2 * H), g (k + l) := by
  calc (H : ℝ) * ∑ t ∈ Ico H (2 * H), g t = ∑ _k ∈ range H, ∑ t ∈ Ico H (2 * H), g t := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ range H, ∑ l ∈ range (2 * H), g (k + l) := by
        refine sum_le_sum fun k hk ↦ ?_
        rw [mem_range] at hk
        have e : ∑ t ∈ Ico H (2 * H), g t = ∑ l ∈ Ico (H - k) (2 * H - k), g (k + l) := by
          rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
          have : 2 * H - k - (H - k) = 2 * H - H := by omega
          rw [this]
          refine sum_congr rfl fun i _ ↦ ?_
          congr 1; omega
        rw [e]
        refine sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun _ _ _ ↦ hg _
        rw [mem_Ico] at hl
        rw [mem_range]; omega
    _ ≤ ∑ k ∈ range (2 * H), ∑ l ∈ range (2 * H), g (k + l) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          fun _ _ _ ↦ sum_nonneg fun _ _ ↦ hg _

variable {ι : Type*}

theorem normSq_trig_eq (α : ι → ℝ) (s : Finset ι) (b : ι → ℂ) (x : ℝ) :
    ((‖∑ r ∈ s, b r * eC (x * α r)‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ s, ∑ r' ∈ s, b r * (starRingEnd ℂ) (b r') * eC (x * (α r - α r')) := by
  push_cast
  rw [← Complex.mul_conj', map_sum, sum_mul_sum]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun r' _ ↦ ?_
  rw [map_mul, ← eC_neg, mul_sub, sub_eq_add_neg, eC_add]; ring

/-- The sum of `|F(c + k + l)|²` over `k, l < K` in terms of the Dirichlet kernel. -/
theorem sum_sum_normSq_eq (α : ι → ℝ) (s : Finset ι) (b : ι → ℂ) (c : ℝ) (K : ℕ) :
    ((∑ k ∈ range K, ∑ l ∈ range K, ‖∑ r ∈ s, b r * eC ((c + k + l) * α r)‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ s, ∑ r' ∈ s, b r * (starRingEnd ℂ) (b r') *
        (eC (c * (α r - α r')) * (∑ k ∈ range K, eC (k * (α r - α r'))) ^ 2) := by
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum, normSq_trig_eq]
  calc ∑ k ∈ range K, ∑ l ∈ range K, ∑ r ∈ s, ∑ r' ∈ s,
        b r * (starRingEnd ℂ) (b r') * eC ((c + k + l) * (α r - α r'))
      = ∑ k ∈ range K, ∑ r ∈ s, ∑ l ∈ range K, ∑ r' ∈ s,
        b r * (starRingEnd ℂ) (b r') * eC ((c + k + l) * (α r - α r')) :=
        sum_congr rfl fun k _ ↦ sum_comm
    _ = ∑ r ∈ s, ∑ k ∈ range K, ∑ l ∈ range K, ∑ r' ∈ s,
        b r * (starRingEnd ℂ) (b r') * eC ((c + k + l) * (α r - α r')) := sum_comm
    _ = ∑ r ∈ s, ∑ k ∈ range K, ∑ r' ∈ s, ∑ l ∈ range K,
        b r * (starRingEnd ℂ) (b r') * eC ((c + k + l) * (α r - α r')) :=
        sum_congr rfl fun r _ ↦ sum_congr rfl fun k _ ↦ sum_comm
    _ = ∑ r ∈ s, ∑ r' ∈ s, ∑ k ∈ range K, ∑ l ∈ range K,
        b r * (starRingEnd ℂ) (b r') * eC ((c + k + l) * (α r - α r')) :=
        sum_congr rfl fun r _ ↦ sum_comm
    _ = _ := by
        refine sum_congr rfl fun r _ ↦ sum_congr rfl fun r' _ ↦ ?_
        have hk : ∀ k l : ℕ, eC ((c + k + l) * (α r - α r')) = eC (c * (α r - α r')) *
            (eC (k * (α r - α r')) * eC (l * (α r - α r'))) := fun k l ↦ by
          rw [add_mul, add_mul, eC_add, eC_add]; ring
        simp_rw [hk]
        rw [sq, sum_mul_sum]
        simp only [mul_sum]

variable [DecidableEq ι]

/-- The dual inequality on the square `k, l < 2H`. -/
theorem dual_square_le (α : ι → ℝ) (s : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (α r - α r')) (b : ι → ℂ) (c : ℝ)
    (K : ℕ) :
    ∑ k ∈ range K, ∑ l ∈ range K, ‖∑ r ∈ s, b r * eC ((c + k + l) * α r)‖ ^ 2 ≤
      ((K : ℝ) ^ 2 + 1 / δ ^ 2) * ∑ r ∈ s, ‖b r‖ ^ 2 := by
  set G : ι → ι → ℝ := fun r r' ↦ ‖∑ k ∈ range K, eC (k * (α r - α r'))‖ ^ 2 with hG
  have hG0 : ∀ r r', 0 ≤ G r r' := fun r r' ↦ by positivity
  have hGsymm : ∀ r r', G r r' = G r' r := fun r r' ↦ by
    simp only [hG]
    rw [← dirichlet_neg K (α r' - α r)]
    congr 3
    ext k; congr 1; ring
  have hGdiag : ∀ r, G r r = (K : ℝ) ^ 2 := fun r ↦ by
    simp [hG, eC_zero]
  have hGsum : ∀ r ∈ s, ∑ r' ∈ s, G r r' ≤ (K : ℝ) ^ 2 + 1 / δ ^ 2 := by
    intro r hr
    rw [← add_sum_erase s _ hr, hGdiag]
    refine add_le_add le_rfl (le_trans (sum_le_sum fun r' hr' ↦ ?_) (sum_spaced_le α s hδ hsep r hr))
    rw [hGsymm]
    have hd : δ ≤ distInt (α r' - α r) :=
      hsep r' (mem_of_mem_erase hr') r hr (ne_of_mem_erase hr')
    exact norm_dirichlet_sq_le K (lt_of_lt_of_le hδ hd)
  set L : ℝ := ∑ k ∈ range K, ∑ l ∈ range K, ‖∑ r ∈ s, b r * eC ((c + k + l) * α r)‖ ^ 2
    with hL
  have hL0 : 0 ≤ L := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
  have h1 : L ≤ ∑ r ∈ s, ∑ r' ∈ s, ‖b r‖ * ‖b r'‖ * G r r' := by
    have hLn : L = ‖(L : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hL0]
    rw [hLn, hL, sum_sum_normSq_eq]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ ↦ (norm_sum_le _ _).trans
      (sum_le_sum fun r' _ ↦ ?_))
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, norm_eC, norm_pow, one_mul]
  have h2 : ∑ r ∈ s, ∑ r' ∈ s, ‖b r‖ * ‖b r'‖ * G r r' ≤
      ∑ r ∈ s, ∑ r' ∈ s, (‖b r‖ ^ 2 / 2 * G r r' + ‖b r'‖ ^ 2 / 2 * G r r') := by
    refine sum_le_sum fun r _ ↦ sum_le_sum fun r' _ ↦ ?_
    have := hG0 r r'
    nlinarith [sq_nonneg (‖b r‖ - ‖b r'‖)]
  have h3 : ∑ r ∈ s, ∑ r' ∈ s, (‖b r‖ ^ 2 / 2 * G r r' + ‖b r'‖ ^ 2 / 2 * G r r') =
      ∑ r ∈ s, ‖b r‖ ^ 2 * ∑ r' ∈ s, G r r' := by
    simp_rw [sum_add_distrib]
    have e : ∑ r ∈ s, ∑ r' ∈ s, ‖b r'‖ ^ 2 / 2 * G r r' =
        ∑ r ∈ s, ∑ r' ∈ s, ‖b r‖ ^ 2 / 2 * G r r' := by
      rw [sum_comm]
      exact sum_congr rfl fun r _ ↦ sum_congr rfl fun r' _ ↦ by rw [hGsymm]
    rw [e, ← sum_add_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun r' _ ↦ by ring
  calc L ≤ ∑ r ∈ s, ‖b r‖ ^ 2 * ∑ r' ∈ s, G r r' := h1.trans (h2.trans h3.le)
    _ ≤ ∑ r ∈ s, ‖b r‖ ^ 2 * ((K : ℝ) ^ 2 + 1 / δ ^ 2) :=
        sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hGsum r hr) (by positivity)
    _ = ((K : ℝ) ^ 2 + 1 / δ ^ 2) * ∑ r ∈ s, ‖b r‖ ^ 2 := by rw [← sum_mul, mul_comm]

/-- **The dual large sieve inequality.** -/
theorem dual_largeSieve (α : ι → ℝ) (s : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (α r - α r')) (b : ι → ℂ) (c : ℝ)
    (N : ℕ) :
    ∑ n ∈ range N, ‖∑ r ∈ s, b r * eC ((c + n) * α r)‖ ^ 2 ≤
      (4 * N + 5 / δ + 4) * ∑ r ∈ s, ‖b r‖ ^ 2 := by
  set H : ℕ := max N ⌈1 / δ⌉₊ with hH
  have hHN : N ≤ H := le_max_left _ _
  have hHδ : 1 / δ ≤ H := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N ⌈1 / δ⌉₊)
  have hδinv : 0 < 1 / δ := by positivity
  have hH0 : (0 : ℝ) < H := lt_of_lt_of_le hδinv hHδ
  have hHle : (H : ℝ) ≤ N + 1 / δ + 1 := by
    have h1 : (⌈1 / δ⌉₊ : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one hδinv.le
    have h2 : (H : ℝ) = max (N : ℝ) (⌈1 / δ⌉₊ : ℝ) := by rw [hH]; push_cast; rfl
    rw [h2]
    exact max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  set B : ℝ := ∑ r ∈ s, ‖b r‖ ^ 2 with hB
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ ↦ by positivity
  set g : ℕ → ℝ := fun t ↦ ‖∑ r ∈ s, b r * eC ((c - H + t) * α r)‖ ^ 2 with hg
  have hsq := dual_square_le α s hδ hsep b (c - H) (2 * H)
  have hwin := window_le g (fun _ ↦ by positivity) H
  have hgsq : ∑ k ∈ range (2 * H), ∑ l ∈ range (2 * H), g (k + l) ≤
      (((2 * H : ℕ) : ℝ) ^ 2 + 1 / δ ^ 2) * B := by
    refine le_of_eq_of_le ?_ hsq
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [hg]
    congr 4
    push_cast; ring_nf
  have hN : ∑ n ∈ range N, ‖∑ r ∈ s, b r * eC ((c + n) * α r)‖ ^ 2 ≤
      ∑ t ∈ Ico H (2 * H), g t := by
    rw [sum_Ico_eq_sum_range]
    have e : 2 * H - H = H := by omega
    rw [e]
    calc ∑ n ∈ range N, ‖∑ r ∈ s, b r * eC ((c + n) * α r)‖ ^ 2
        = ∑ n ∈ range N, g (H + n) := by
          refine sum_congr rfl fun n _ ↦ ?_
          simp only [hg]
          congr 4
          push_cast; ring_nf
      _ ≤ ∑ n ∈ range H, g (H + n) :=
          sum_le_sum_of_subset_of_nonneg (range_mono hHN) fun _ _ _ ↦ by positivity
  have hmain : (H : ℝ) * ∑ t ∈ Ico H (2 * H), g t ≤ (((2 * H : ℕ) : ℝ) ^ 2 + 1 / δ ^ 2) * B :=
    hwin.trans hgsq
  have hfin : ∑ t ∈ Ico H (2 * H), g t ≤ (4 * H + 1 / (H * δ ^ 2)) * B := by
    rw [← mul_le_mul_iff_of_pos_left hH0]
    refine hmain.trans (le_of_eq ?_)
    push_cast
    field_simp
    ring
  have hconst : 4 * (H : ℝ) + 1 / (H * δ ^ 2) ≤ 4 * N + 5 / δ + 4 := by
    have h1 : 1 / ((H : ℝ) * δ ^ 2) ≤ 1 / δ := by
      rw [div_le_div_iff₀ (by positivity) hδ]
      have : 1 ≤ (H : ℝ) * δ := by
        have := (div_le_iff₀ hδ).1 hHδ
        linarith
      nlinarith
    have h2 : 4 * (1 / δ) + 1 / δ = 5 / δ := by ring
    linarith
  calc ∑ n ∈ range N, ‖∑ r ∈ s, b r * eC ((c + n) * α r)‖ ^ 2
      ≤ ∑ t ∈ Ico H (2 * H), g t := hN
    _ ≤ (4 * H + 1 / (H * δ ^ 2)) * B := hfin
    _ ≤ (4 * N + 5 / δ + 4) * B := mul_le_mul_of_nonneg_right hconst hB0

/-- **The large sieve inequality.** If the `α_r` are `δ`-separated modulo `1`, then
`∑_r |∑_{n < N} a_n e((M + n) α_r)|² ≤ (4N + 5/δ + 4) ∑_{n < N} |a_n|²`. -/
theorem largeSieve (α : ι → ℝ) (s : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (α r - α r')) (M : ℝ) (N : ℕ)
    (a : ℕ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ range N, a n * eC ((M + n) * α r)‖ ^ 2 ≤
      (4 * N + 5 / δ + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 :=
  duality s (range N) (fun r n ↦ eC ((M + n) * α r)) (by positivity)
    (fun b ↦ dual_largeSieve α s hδ hsep b M N) a

end ElliottHalberstam
