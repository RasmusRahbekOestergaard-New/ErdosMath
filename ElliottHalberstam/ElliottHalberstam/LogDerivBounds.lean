/-
Bounds for the Dirichlet series of `Λ(n) χ(n) (log n)^k` to the right of `Re s = 1`.
-/
import ElliottHalberstam.LFunctionLowerBounds

/-!
# The Dirichlet series of `Λ χ (log)^k`

For `Re s > 1` write `W_j = ∑ χ(n) (log n)^j n^{-s}` and `A_j = ∑ Λ(n) χ(n) (log n)^j n^{-s}`, so
that `W_j = (−1)^j L^{(j)}(s, χ)` and `A_j = (−1)^j (−L'/L)^{(j)}(s, χ)`.  Differentiating
`−L' = (−L'/L) · L` repeatedly gives the Leibniz identities

`W_{m+1} = ∑_{i + j = m} (m choose i) A_i W_j`  (`LSeries_logMul_iterate_leibniz`),

which determine the `A_k` recursively.  If `|W_j| ≤ P^{j+1}` for `j ≤ k + 1` and `|W_0| ≥ δ`,
with `P ≥ 1 ≥ δ > 0`, then `|A_k| ≤ c_k (P²/δ)^{k+1}` (`exists_bound_of_leibniz`,
`exists_norm_LSeries_vonMangoldt_logPow_le`).
-/

open Finset LSeries Filter Topology

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- The derivative of the `L`-series of `(log)^i f`. -/
theorem hasDerivAt_LSeries_logMul_iterate {f : ℕ → ℂ} (i : ℕ) {s : ℂ}
    (h : abscissaOfAbsConv f < s.re) :
    HasDerivAt (fun z ↦ LSeries (logMul^[i] f) z) (-LSeries (logMul^[i + 1] f) s) s := by
  have h' := LSeries_hasDerivAt (f := logMul^[i] f) (s := s)
    (by rwa [LSeries.absicssaOfAbsConv_logPowMul])
  rwa [← Function.iterate_succ_apply' logMul i f] at h'

/-- **Leibniz identities.**  If `L(log · g) = L(f) L(g)` on `Re s > 1`, then
`L(log^{m+1} g) = ∑_{i + j = m} (m choose i) L(log^i f) L(log^j g)` there. -/
theorem LSeries_logMul_iterate_leibniz {f g : ℕ → ℂ} (hf : abscissaOfAbsConv f ≤ 1)
    (hg : abscissaOfAbsConv g ≤ 1)
    (h0 : ∀ s : ℂ, 1 < s.re → LSeries (logMul g) s = LSeries f s * LSeries g s) :
    ∀ (m : ℕ) (s : ℂ), 1 < s.re → LSeries (logMul^[m + 1] g) s
      = ∑ ij ∈ antidiagonal m, (m.choose ij.1 : ℂ)
          * (LSeries (logMul^[ij.1] f) s * LSeries (logMul^[ij.2] g) s) := by
  intro m
  induction m with
  | zero => intro s hs; simpa using h0 s hs
  | succ m ih =>
    intro s hs
    have hs' : (1 : EReal) < (s.re : EReal) := by exact_mod_cast hs
    have hfs : abscissaOfAbsConv f < s.re := lt_of_le_of_lt hf hs'
    have hgs : abscissaOfAbsConv g < s.re := lt_of_le_of_lt hg hs'
    have hopen : ∀ᶠ z in 𝓝 s, 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    have hL : HasDerivAt (fun z ↦ LSeries (logMul^[m + 1] g) z)
        (-LSeries (logMul^[m + 1 + 1] g) s) s := hasDerivAt_LSeries_logMul_iterate (m + 1) hgs
    have hR : HasDerivAt (fun z ↦ ∑ ij ∈ antidiagonal m, (m.choose ij.1 : ℂ)
          * (LSeries (logMul^[ij.1] f) z * LSeries (logMul^[ij.2] g) z))
        (∑ ij ∈ antidiagonal m, (m.choose ij.1 : ℂ)
          * (-LSeries (logMul^[ij.1 + 1] f) s * LSeries (logMul^[ij.2] g) s
            + LSeries (logMul^[ij.1] f) s * -LSeries (logMul^[ij.2 + 1] g) s)) s :=
      HasDerivAt.fun_sum fun ij _ ↦ ((hasDerivAt_LSeries_logMul_iterate ij.1 hfs).mul
        (hasDerivAt_LSeries_logMul_iterate ij.2 hgs)).const_mul _
    have heq := hL.unique (hR.congr_of_eventuallyEq (hopen.mono fun z hz ↦ ih z hz))
    have hP := sum_antidiagonal_choose_succ_mul (R := ℂ)
      (fun i j ↦ LSeries (logMul^[i] f) s * LSeries (logMul^[j] g) s) m
    have hsymm : ∑ ij ∈ antidiagonal m, (m.choose ij.2 : ℂ)
          * (LSeries (logMul^[ij.1 + 1] f) s * LSeries (logMul^[ij.2] g) s)
        = ∑ ij ∈ antidiagonal m, (m.choose ij.1 : ℂ)
          * (LSeries (logMul^[ij.1 + 1] f) s * LSeries (logMul^[ij.2] g) s) :=
      sum_congr rfl fun ij hij ↦ by
        rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    rw [hP, hsymm, ← sum_add_distrib, neg_eq_iff_eq_neg.1 heq, ← sum_neg_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring

/-- **Solving the Leibniz identities.**  If `W_{m+1} = ∑_{i+j=m} (m choose i) A_i W_j` for
`m ≤ k`, `|W_j| ≤ P^{j+1}` for `j ≤ k + 1` and `|W_0| ≥ δ`, with `P ≥ 1 ≥ δ > 0`, then
`|A_k| ≤ c (P²/δ)^{k+1}` with `c` depending only on `k`. -/
theorem exists_bound_of_leibniz (k : ℕ) :
    ∃ c ≥ (1 : ℝ), ∀ (A W : ℕ → ℂ) (P δ : ℝ), 1 ≤ P → 0 < δ → δ ≤ 1 → δ ≤ ‖W 0‖ →
      (∀ j ≤ k + 1, ‖W j‖ ≤ P ^ (j + 1)) →
      (∀ m ≤ k, W (m + 1)
        = ∑ ij ∈ antidiagonal m, (m.choose ij.1 : ℂ) * (A ij.1 * W ij.2)) →
      ‖A k‖ ≤ c * (P ^ 2 / δ) ^ (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    choose! c hc1 hc using ih
    have hsum0 : 0 ≤ ∑ i ∈ range k, (k.choose i : ℝ) * c i :=
      sum_nonneg fun i hi ↦ mul_nonneg (Nat.cast_nonneg _)
        (zero_le_one.trans (hc1 i (mem_range.1 hi)))
    refine ⟨1 + ∑ i ∈ range k, (k.choose i : ℝ) * c i, by linarith,
      fun A W P δ hP hδ hδ1 hW0 hW hI ↦ ?_⟩
    set Y : ℝ := P ^ 2 / δ with hY
    have hP0 : 0 < P := by linarith
    have hY0 : 0 < Y := by rw [hY]; positivity
    have hYδ : ∀ m : ℕ, Y ^ m * δ ^ m = (P ^ 2) ^ m := fun m ↦ by
      rw [hY, div_pow, div_mul_cancel₀ _ (pow_ne_zero m hδ.ne')]
    -- `P^(m+1) ≤ δ Y^m` for `m ≥ 1`
    have haux : ∀ m : ℕ, 1 ≤ m → P ^ (m + 1) ≤ δ * Y ^ m := by
      intro m hm
      have h1 : P ^ (m + 1) ≤ (P ^ 2) ^ m := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hP (by omega)
      have h2 : δ ^ m ≤ δ := pow_le_of_le_one hδ.le hδ1 (by omega)
      calc P ^ (m + 1) ≤ (P ^ 2) ^ m := h1
        _ = Y ^ m * δ ^ m := (hYδ m).symm
        _ ≤ Y ^ m * δ := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = δ * Y ^ m := mul_comm _ _
    have hA : ∀ i ∈ range k, ‖A i‖ ≤ c i * Y ^ (i + 1) := fun i hi ↦
      hc i (mem_range.1 hi) A W P δ hP hδ hδ1 hW0
        (fun j hj ↦ hW j (by have := mem_range.1 hi; omega))
        (fun m hm ↦ hI m (by have := mem_range.1 hi; omega))
    have hid := hI k le_rfl
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ] at hid
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self] at hid
    have hAk : A k * W 0 = W (k + 1) - ∑ i ∈ range k, (k.choose i : ℂ) * (A i * W (k - i)) := by
      rw [hid]; ring
    have hterm : ∀ i ∈ range k, ‖(k.choose i : ℂ) * (A i * W (k - i))‖
        ≤ δ * Y ^ (k + 1) * ((k.choose i : ℝ) * c i) := by
      intro i hi
      have hik := mem_range.1 hi
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have h1 := hA i hi
      have h2 : ‖W (k - i)‖ ≤ δ * Y ^ (k - i) :=
        (hW (k - i) (by omega)).trans (haux (k - i) (by omega))
      have hci : 0 ≤ c i := zero_le_one.trans (hc1 i hik)
      calc (k.choose i : ℝ) * (‖A i‖ * ‖W (k - i)‖)
          ≤ (k.choose i : ℝ) * ((c i * Y ^ (i + 1)) * (δ * Y ^ (k - i))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
              (Nat.cast_nonneg _)
        _ = δ * (Y ^ (i + 1) * Y ^ (k - i)) * ((k.choose i : ℝ) * c i) := by ring
        _ = δ * Y ^ (k + 1) * ((k.choose i : ℝ) * c i) := by
            rw [← pow_add, show i + 1 + (k - i) = k + 1 by omega]
    have hkey : ‖A k‖ * δ ≤ (1 + ∑ i ∈ range k, (k.choose i : ℝ) * c i) * Y ^ (k + 1) * δ := by
      calc ‖A k‖ * δ ≤ ‖A k‖ * ‖W 0‖ := mul_le_mul_of_nonneg_left hW0 (norm_nonneg _)
        _ = ‖A k * W 0‖ := (norm_mul _ _).symm
        _ ≤ ‖W (k + 1)‖ + ‖∑ i ∈ range k, (k.choose i : ℂ) * (A i * W (k - i))‖ := by
            rw [hAk]; exact norm_sub_le _ _
        _ ≤ δ * Y ^ (k + 1) + ∑ i ∈ range k, δ * Y ^ (k + 1) * ((k.choose i : ℝ) * c i) :=
            add_le_add ((hW (k + 1) le_rfl).trans (haux (k + 1) (by omega)))
              ((norm_sum_le _ _).trans (sum_le_sum hterm))
        _ = (1 + ∑ i ∈ range k, (k.choose i : ℝ) * c i) * Y ^ (k + 1) * δ := by
            rw [← mul_sum]; ring
    exact le_of_mul_le_mul_right hkey hδ

/-- `(log)^j f` in closed form. -/
theorem logMul_iterate_apply (f : ℕ → ℂ) (j n : ℕ) :
    logMul^[j] f n = ((Real.log n : ℝ) : ℂ) ^ j * f n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', logMul, ih, Complex.natCast_log, pow_succ]; ring

/-- **The Dirichlet series of `Λ χ (log)^k`.**  If `|∑ χ(n) (log n)^j n^{-s}| ≤ P^{j+1}` for
`j ≤ k + 1` and `|L(s, χ)| ≥ δ`, with `P ≥ 1 ≥ δ > 0`, then
`|∑ Λ(n) χ(n) (log n)^k n^{-s}| ≤ c (P²/δ)^{k+1}`, with `c` depending only on `k`. -/
theorem exists_norm_LSeries_vonMangoldt_logPow_le (k : ℕ) :
    ∃ c ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
      ∀ P δ : ℝ, 1 ≤ P → 0 < δ → δ ≤ 1 → δ ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ →
      (∀ j ≤ k + 1,
        ‖LSeries (fun n ↦ χ (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j) s‖ ≤ P ^ (j + 1)) →
      ‖LSeries (fun n ↦ χ (n : ZMod q) * (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s‖
        ≤ c * (P ^ 2 / δ) ^ (k + 1) := by
  obtain ⟨c, hc1, hc⟩ := exists_bound_of_leibniz k
  refine ⟨c, hc1, fun q _ χ s hs P δ hP hδ hδ1 hL hW ↦ ?_⟩
  set g : ℕ → ℂ := fun n : ℕ ↦ χ n with hg
  set f : ℕ → ℂ := (fun n : ℕ ↦ χ n) * (fun n : ℕ ↦ (Λ n : ℂ)) with hf
  have hgabs : abscissaOfAbsConv g ≤ 1 :=
    (DirichletCharacter.absicssaOfAbsConv_eq_one (NeZero.ne q) χ).le
  have hfabs : abscissaOfAbsConv f ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by simpa using hy)
  have h0 : ∀ z : ℂ, 1 < z.re → LSeries (logMul g) z = LSeries f z * LSeries g z := by
    intro z hz
    have hz' : abscissaOfAbsConv g < z.re :=
      lt_of_le_of_lt hgabs (by exact_mod_cast hz)
    have h1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hz
    have hne := DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hz
    rw [LSeries_deriv hz', neg_neg] at h1
    rw [hf, h1, div_mul_cancel₀ _ hne]
  have hI := LSeries_logMul_iterate_leibniz hfabs hgabs h0
  have hWeq : ∀ j, LSeries (logMul^[j] g) s
      = LSeries (fun n ↦ χ (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j) s := fun j ↦
    LSeries_congr (fun {n} _ ↦ by rw [logMul_iterate_apply, hg, mul_comm]) s
  have hAeq : LSeries (logMul^[k] f) s
      = LSeries (fun n ↦ χ (n : ZMod q) * (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s :=
    LSeries_congr (fun {n} _ ↦ by rw [logMul_iterate_apply, hf, Pi.mul_apply, mul_comm]) s
  rw [← hAeq]
  refine hc (fun i ↦ LSeries (logMul^[i] f) s) (fun j ↦ LSeries (logMul^[j] g) s) P δ hP hδ hδ1
    ?_ (fun j hj ↦ by rw [hWeq j]; exact hW j hj) (fun m _ ↦ hI m s hs)
  simpa [hg] using hL

/-- **The Dirichlet series of `Λ χ (log)^k` near `Re s = 1`, assuming Siegel's theorem.**  For
every `k` and `ε > 0` there are `M, c > 0` such that for every non-principal `χ` mod `q` and
every `s` with `1 < σ ≤ 2` and `σ − 1 ≤ c q^{-ε}` (`σ = Re s`),
`|∑ Λ(n) χ(n) (log n)^k n^{-s}| ≤ M ((1 + log (q (k + 1 + |s|)))³ (σ − 1)^{-3/4} q^ε)^{k+1}`. -/
theorem exists_norm_LSeries_vonMangoldt_le_of_siegel (hS : SiegelStatement) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → s.re - 1 ≤ c * (q : ℝ) ^ (-ε) →
      ‖LSeries (fun n ↦ χ (n : ZMod q) * (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s‖
        ≤ M * ((1 + Real.log (q * ((k + 1 : ℕ) + ‖s‖))) ^ 3 * (s.re - 1) ^ (-(3 / 4 : ℝ))
          * (q : ℝ) ^ ε) ^ (k + 1) := by
  obtain ⟨c₀, hc₀, hlow⟩ := exists_le_norm_LSeries_of_siegel hS hε
  choose Cj hCj hj using exists_norm_LSeries_char_le
  obtain ⟨ck, hck1, hck⟩ := exists_norm_LSeries_vonMangoldt_logPow_le k
  set c₃ : ℝ := min c₀ 1 with hc₃
  have hc₃0 : 0 < c₃ := lt_min hc₀ one_pos
  have hc₃1 : c₃ ≤ 1 := min_le_right _ _
  set Cmax : ℝ := 1 + ∑ j ∈ range (k + 2), Cj j with hCmax
  have hsum0 : 0 ≤ ∑ j ∈ range (k + 2), Cj j := sum_nonneg fun j _ ↦ (hCj j).le
  have hCmax1 : 1 ≤ Cmax := by rw [hCmax]; linarith
  have hCjle : ∀ j ≤ k + 1, Cj j ≤ Cmax := fun j hj' ↦ by
    have := single_le_sum (f := Cj) (fun i _ ↦ (hCj i).le) (mem_range.2 (by omega : j < k + 2))
    rw [hCmax]; linarith
  refine ⟨ck * (Cmax ^ 2 / c₃) ^ (k + 1), by positivity, c₃, hc₃0,
    fun q _ χ hχ s hs hs2 hsc ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hsn : 1 ≤ ‖s‖ := hs.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hqs : 1 ≤ q * ‖s‖ := one_le_mul_of_one_le_of_one_le hq1 hsn
  set T : ℝ := 1 + Real.log (q * ‖s‖) with hT
  have hT1 : 1 ≤ T := by have := Real.log_nonneg hqs; rw [hT]; linarith
  set T' : ℝ := 1 + Real.log (q * ((k + 1 : ℕ) + ‖s‖)) with hT'
  have hmono : ∀ j : ℕ, j ≤ k + 1 →
      1 + Real.log (q * (j + ‖s‖)) ≤ T' := by
    intro j hj'
    have hjk : (j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hj'
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : Real.log (q * (j + ‖s‖)) ≤ Real.log (q * ((k + 1 : ℕ) + ‖s‖)) :=
      Real.log_le_log (mul_pos hq0 (by linarith))
        (mul_le_mul_of_nonneg_left (by linarith) hq0.le)
    rw [hT']; linarith
  have hTT' : T ≤ T' := by
    have := hmono 0 (Nat.zero_le _)
    simpa [hT] using this
  have hT'1 : 1 ≤ T' := hT1.trans hTT'
  set X : ℝ := (s.re - 1) ^ (3 / 4 : ℝ) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos (by linarith) _
  have hX1 : X ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
  set Q : ℝ := (q : ℝ) ^ (-ε) with hQ
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hq0 _
  have hQ1 : Q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith)
  have hXinv : (s.re - 1) ^ (-(3 / 4 : ℝ)) = X⁻¹ := by
    rw [hX, Real.rpow_neg (by linarith)]
  have hQinv : (q : ℝ) ^ ε = Q⁻¹ := by
    rw [hQ, Real.rpow_neg hq0.le, inv_inv]
  set δ : ℝ := c₃ * X * Q / T with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by linarith)]
    calc c₃ * X * Q ≤ 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul hc₃1 hX1 hX0.le zero_le_one) hQ1 hQ0.le (by norm_num)
      _ ≤ T := by linarith
  have hδL : δ ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ := by
    have h := hlow q χ hχ s hs hs2
      (hsc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hQ0.le))
    refine le_trans ?_ h
    rw [hδ]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hX0.le) hQ0.le
  set P : ℝ := Cmax * T' with hP
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le hCmax1 hT'1
  have hW : ∀ j ≤ k + 1,
      ‖LSeries (fun n ↦ χ (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j) s‖ ≤ P ^ (j + 1) := by
    intro j hj'
    have h := hj j q χ hχ s hs.le
    have hbase0 : 0 ≤ 1 + Real.log (q * (j + ‖s‖)) := by
      have : 1 ≤ q * (j + ‖s‖) :=
        one_le_mul_of_one_le_of_one_le hq1 (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
      have := Real.log_nonneg this; linarith
    calc _ ≤ Cj j * (1 + Real.log (q * (j + ‖s‖))) ^ (j + 1) := h
      _ ≤ Cmax ^ (j + 1) * T' ^ (j + 1) :=
          mul_le_mul ((hCjle j hj').trans (le_self_pow₀ hCmax1 (by omega)))
            (pow_le_pow_left₀ hbase0 (hmono j hj') _) (by positivity) (by positivity)
      _ = P ^ (j + 1) := by rw [hP, mul_pow]
  have hmain := hck q χ s hs P δ hP1 hδ0 hδ1 hδL hW
  refine hmain.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [← mul_pow, hXinv, hQinv]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [hP, hδ]
  have hT0 : 0 < T := by linarith
  have hT'0 : 0 < T' := by linarith
  have e : (Cmax * T') ^ 2 / (c₃ * X * Q / T) = Cmax ^ 2 / c₃ * (T' ^ 2 * T * X⁻¹ * Q⁻¹) := by
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : T' ^ 2 * T ≤ T' ^ 3 := by
    calc T' ^ 2 * T ≤ T' ^ 2 * T' := mul_le_mul_of_nonneg_left hTT' (by positivity)
      _ = T' ^ 3 := by ring
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (inv_pos.2 hX0).le)
    (inv_pos.2 hQ0).le

end ElliottHalberstam
