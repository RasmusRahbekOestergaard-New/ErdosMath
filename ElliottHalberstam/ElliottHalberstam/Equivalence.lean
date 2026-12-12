import ElliottHalberstam.PartialSummation

/-!
# The `π`, `ϑ` and `ψ` forms of the Elliott–Halberstam conjecture are equivalent

`ElliottHalberstam/PartialSummation.lean` bounds `E(N; q)` by a weighted sum of the
`E_ϑ(n; q)`, `n ≤ N`, and conversely. Summing over `q ≤ Q` and splitting the `n` into those with
`Q ≤ n^θ'` (where the hypothesis at level `θ'` applies) and the rest (which are `≤ 2 N^(θ/θ')`,
where a trivial bound suffices) gives, for `0 < θ < θ' ≤ 1`,

* `ehLevel_of_ehLevelTheta`: `EHLevelTheta θ' → EHLevel θ`;
* `ehLevelTheta_of_ehLevel`: `EHLevel θ' → EHLevelTheta θ`.

The level drops slightly, which is harmless for the conjecture (all `θ < 1`):

* `elliottHalberstamConjecture_iff_theta`, `elliottHalberstamConjecture_iff_psi`.
-/

open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-! ### Trivial bounds -/

/-- A residue class mod `q` contains at most `n/q + 1` of the integers `1, …, n`. -/
theorem card_class_le (n : ℕ) {q : ℕ} (a : ZMod q) :
    #{m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} ≤ n / q + 1 := by
  have hinj : Set.InjOn (fun m ↦ m / q) ({m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : Finset ℕ) := by
    intro m hm m' hm' h
    rw [mem_coe, mem_filter] at hm hm'
    have hmod : m % q = m' % q :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hm.2.trans hm'.2.symm)
    simp only at h
    rw [← Nat.div_add_mod m q, ← Nat.div_add_mod m' q, h, hmod]
  have hmaps : ∀ m ∈ ({m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : Finset ℕ),
      m / q ∈ range (n / q + 1) := by
    intro m hm
    rw [mem_filter, mem_Ioc] at hm
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2))
  simpa using card_le_card_of_injOn _ hmaps hinj

theorem card_class_le_real (n : ℕ) {q : ℕ} (a : ZMod q) :
    (#{m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : ℝ) ≤ (n : ℝ) / q + 1 := by
  have h : (#{m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : ℝ) ≤ ((n / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast card_class_le n a
  exact h.trans (by gcongr; exact Nat.cast_div_le)

theorem thetaMod_nonneg (x : ℝ) (q : ℕ) (a : ZMod q) : 0 ≤ thetaMod x q a :=
  sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _

theorem thetaMod_le (n q : ℕ) (a : ZMod q) :
    thetaMod n q a ≤ Real.log n * ((n : ℝ) / q + 1) := by
  rw [thetaMod, Nat.floor_natCast]
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  calc ∑ p ∈ Ioc 0 n with ((p : ℕ) : ZMod q) = a ∧ p.Prime, Real.log p
      ≤ #{p ∈ Ioc 0 n | ((p : ℕ) : ZMod q) = a ∧ p.Prime} • Real.log n := by
        refine sum_le_card_nsmul _ _ _ fun p hp ↦ ?_
        rw [mem_filter, mem_Ioc] at hp
        exact Real.log_le_log (by exact_mod_cast hp.1.1) (by exact_mod_cast hp.1.2)
    _ = Real.log n * #{p ∈ Ioc 0 n | ((p : ℕ) : ZMod q) = a ∧ p.Prime} := by
        rw [nsmul_eq_mul, mul_comm]
    _ ≤ Real.log n * #{p ∈ Ioc 0 n | ((p : ℕ) : ZMod q) = a} := by
        refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card fun p hp ↦ ?_)) hlog
        rw [mem_filter] at hp ⊢
        exact ⟨hp.1, hp.2.1⟩
    _ ≤ Real.log n * ((n : ℝ) / q + 1) :=
        mul_le_mul_of_nonneg_left (card_class_le_real n a) hlog

theorem ETheta_le_trivial (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ETheta n q ≤ Real.log n * ((n : ℝ) / q + 1) + 2 * n * ((q.totient : ℝ))⁻¹ := by
  have : NeZero q := ⟨by omega⟩
  refine ciSup_le fun u ↦ ?_
  have h1 := thetaMod_nonneg n q u
  have h2 : Chebyshev.theta n ≤ 2 * n := by
    have h := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (Nat.cast_nonneg n)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h3 : 0 ≤ Chebyshev.theta n / (q.totient : ℝ) :=
    div_nonneg (Chebyshev.theta_nonneg _) (Nat.cast_nonneg _)
  calc |thetaMod n q u - Chebyshev.theta n / (q.totient : ℝ)|
      ≤ |thetaMod n q u| + |Chebyshev.theta n / (q.totient : ℝ)| := abs_sub _ _
    _ = thetaMod n q u + Chebyshev.theta n * ((q.totient : ℝ))⁻¹ := by
        rw [abs_of_nonneg h1, abs_of_nonneg h3, div_eq_mul_inv]
    _ ≤ Real.log n * ((n : ℝ) / q + 1) + 2 * n * ((q.totient : ℝ))⁻¹ :=
        add_le_add (thetaMod_le n q u)
          (mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 (Nat.cast_nonneg _)))

theorem E_le_trivial (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    E n q ≤ 1 * ((n : ℝ) / q + 1) + 2 * n * ((q.totient : ℝ))⁻¹ := by
  have : NeZero q := ⟨by omega⟩
  refine ciSup_le fun u ↦ ?_
  have h1 : (primeCountingMod n q u : ℝ) ≤ (n : ℝ) / q + 1 := by
    refine le_trans ?_ (card_class_le_real n (u : ZMod q))
    rw [primeCountingMod_eq]
    refine Nat.cast_le.2 (card_le_card fun p hp ↦ ?_)
    rw [mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have h2 : (Nat.primeCounting n : ℝ) ≤ n := by
    rw [primeCounting_eq]
    have : #{m ∈ Ioc 0 n | m.Prime} ≤ n := by simpa using card_filter_le (Ioc 0 n) Nat.Prime
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hinv : 0 ≤ ((q.totient : ℝ))⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have h3 : 0 ≤ (Nat.primeCounting n : ℝ) / (q.totient : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc |(primeCountingMod n q u : ℝ) - (Nat.primeCounting n : ℝ) / (q.totient : ℝ)|
      ≤ |(primeCountingMod n q u : ℝ)| + |(Nat.primeCounting n : ℝ) / (q.totient : ℝ)| :=
        abs_sub _ _
    _ = (primeCountingMod n q u : ℝ) + (Nat.primeCounting n : ℝ) * ((q.totient : ℝ))⁻¹ := by
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg h3, div_eq_mul_inv]
    _ ≤ 1 * ((n : ℝ) / q + 1) + 2 * n * ((q.totient : ℝ))⁻¹ := by
        rw [one_mul]
        refine add_le_add h1 (mul_le_mul_of_nonneg_right ?_ hinv)
        linarith

/-- The common shape of the two trivial bounds, summed over `q ≤ Q`. -/
theorem sum_trivial_le {n N Q : ℕ} (hN : 1 ≤ N) (hQ : Q ≤ N + 1) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 2 + Real.log N) :
    ∑ q ∈ Icc 1 Q, (c * ((n : ℝ) / q + 1) + 2 * n * ((q.totient : ℝ))⁻¹) ≤
      5 * (2 + Real.log N) ^ 3 * (n + Q) := by
  set ℓ : ℝ := 2 + Real.log N with hℓ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hℓ2 : 2 ≤ ℓ := by rw [hℓ]; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hQN : (Q : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hQ
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ 1 + Real.log N := by
    have h2 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * N) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at h2
    have := Real.log_two_lt_d9
    linarith
  have hlogQ : Real.log Q ≤ 1 + Real.log N := by
    rcases Nat.eq_zero_or_pos Q with h0 | hpos
    · rw [h0]; simp; linarith
    · exact (Real.log_le_log (by exact_mod_cast hpos) hQN).trans hlogN1
  have hharm : ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹ ≤ ℓ := by
    have h := harmonic_le_one_add_log Q
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    rw [hℓ]; linarith
  have hlog2Q : (Nat.log 2 Q : ℝ) + 1 ≤ 2 * ℓ := by
    have := natLog_le (X := Q) (x := (N : ℝ) + 1) (by linarith) hQN
    rw [hℓ]; linarith
  have htot : ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ ≤ 2 * ℓ * ℓ := by
    refine (sum_inv_totient_le Q).trans ?_
    have h1 : 1 + Real.log Q ≤ ℓ := by rw [hℓ]; linarith
    have h0 : 0 ≤ 1 + Real.log Q := by
      have := Real.log_natCast_nonneg Q; linarith
    exact mul_le_mul hlog2Q h1 h0 (by linarith)
  have hsum : ∑ q ∈ Icc 1 Q, (c * ((n : ℝ) / q + 1) + 2 * n * ((q.totient : ℝ))⁻¹) =
      c * (n * ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹ + Q) +
        2 * n * ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ := by
    simp only [div_eq_mul_inv]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum]
    simp
  rw [hsum]
  have hℓsq : ℓ ^ 2 ≤ ℓ ^ 3 := by nlinarith [sq_nonneg ℓ]
  have hℓ1 : ℓ ≤ ℓ ^ 3 := by nlinarith [sq_nonneg ℓ]
  calc c * (n * ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹ + Q) + 2 * n * ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹
      ≤ ℓ * (n * ℓ + Q) + 2 * n * (2 * ℓ * ℓ) := by
        have : 0 ≤ ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹ := sum_nonneg fun _ _ ↦ by positivity
        gcongr
    _ = 5 * n * ℓ ^ 2 + ℓ * Q := by ring
    _ ≤ 5 * n * ℓ ^ 3 + 5 * ℓ ^ 3 * Q := by
        have : ℓ * Q ≤ 5 * ℓ ^ 3 * Q := by nlinarith
        have : 5 * n * ℓ ^ 2 ≤ 5 * n * ℓ ^ 3 := by gcongr
        linarith
    _ = 5 * ℓ ^ 3 * (n + Q) := by ring

/-! ### Comparing `t / (log t)^A` at two points -/

theorem exists_div_log_rpow_le {A : ℝ} (hA : 0 < A) :
    ∃ K > (0 : ℝ), ∀ y x : ℝ, 2 ≤ y → y ≤ x →
      y / Real.log y ^ A ≤ K * x / Real.log x ^ A := by
  obtain ⟨K₀, hK₀, hb⟩ := exists_polylog_le_rpow (B := A) (δ := 1) hA one_pos
  refine ⟨2 ^ A * K₀, by positivity, fun y x hy hyx ↦ ?_⟩
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by linarith
  set u : ℝ := x / y with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hy0]; linarith
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlogy : 1 / 2 ≤ Real.log y := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
    linarith
  have hlogx : Real.log x = Real.log y + Real.log u := by
    rw [hu, Real.log_div hx0.ne' hy0.ne']; ring
  have hlogx0 : 0 ≤ Real.log x := by rw [hlogx]; linarith
  have h1 : Real.log x ≤ Real.log y * (2 * (2 + Real.log u)) := by
    rw [hlogx]; nlinarith
  have h2 : Real.log x ^ A ≤ Real.log y ^ A * (2 ^ A * (2 + Real.log u) ^ A) := by
    calc Real.log x ^ A ≤ (Real.log y * (2 * (2 + Real.log u))) ^ A :=
          Real.rpow_le_rpow hlogx0 h1 hA.le
      _ = Real.log y ^ A * (2 ^ A * (2 + Real.log u) ^ A) := by
          rw [Real.mul_rpow (by linarith) (by positivity),
            Real.mul_rpow (by norm_num) (by linarith)]
  have h3 := hb u hu1
  rw [Real.rpow_one] at h3
  have hlogyA : 0 < Real.log y ^ A := Real.rpow_pos_of_pos (by linarith) A
  have hlogxA : 0 < Real.log x ^ A := by
    refine Real.rpow_pos_of_pos ?_ A
    rw [hlogx]; linarith
  rw [div_le_div_iff₀ hlogyA hlogxA]
  have hux : u * y = x := by rw [hu]; field_simp
  calc y * Real.log x ^ A ≤ y * (Real.log y ^ A * (2 ^ A * (2 + Real.log u) ^ A)) :=
        mul_le_mul_of_nonneg_left h2 hy0.le
    _ ≤ y * (Real.log y ^ A * (2 ^ A * (K₀ * u))) := by gcongr
    _ = 2 ^ A * K₀ * (u * y) * Real.log y ^ A := by ring
    _ = 2 ^ A * K₀ * x * Real.log y ^ A := by rw [hux]

/-! ### The transfer argument -/

/-- Abstract form of the partial summation argument. If `E₂(N; q)` is bounded by a weighted sum
of the `E₁(n; q)`, `2 ≤ n ≤ N`, with total weight `O(log N)`, if `E₁` satisfies the trivial bound
on average over `q`, and if `E₁` satisfies the Elliott–Halberstam bound at level `θ'`, then `E₂`
satisfies it at every level `θ < θ'` (with the sum over any `Q ≤ (N + 1)^θ`). -/
theorem transfer {E₁ E₂ : ℕ → ℕ → ℝ} {α w : ℕ → ℝ} {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ')
    (hθ'1 : θ' ≤ 1) (h1nn : ∀ n q, 0 ≤ E₁ n q)
    (hα : ∀ N, 2 ≤ N → 0 ≤ α N) (hw : ∀ n, 2 ≤ n → 0 ≤ w n)
    (htot : ∀ N, 2 ≤ N → α N + ∑ n ∈ Ico 2 N, w n ≤ 2 * (2 + Real.log N))
    (hAbel : ∀ N q, 2 ≤ N → 1 ≤ q → E₂ N q ≤ α N * E₁ N q + ∑ n ∈ Ico 2 N, w n * E₁ n q)
    (htriv : ∀ n N Q : ℕ, 2 ≤ n → n ≤ N → Q ≤ N + 1 →
      ∑ q ∈ Icc 1 Q, E₁ n q ≤ 5 * (2 + Real.log N) ^ 3 * (n + Q))
    (hsrc : ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ n : ℕ, 2 < n →
      ∑ q ∈ Icc 1 ⌊(n : ℝ) ^ θ'⌋₊, E₁ n q ≤ C * n / Real.log n ^ A)
    {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ N Q : ℕ, 2 ≤ N → (Q : ℝ) ≤ ((N : ℝ) + 1) ^ θ →
      ∑ q ∈ Icc 1 Q, E₂ N q ≤ C * N / Real.log N ^ A := by
  have hθ'0 : 0 < θ' := hθ.trans hθθ'
  set η : ℝ := θ / θ' with hη
  have hη0 : 0 < η := div_pos hθ hθ'0
  have hη1 : η < 1 := by rw [hη, div_lt_one hθ'0]; exact hθθ'
  have hθη : θ ≤ η := by rw [hη, le_div_iff₀ hθ'0]; nlinarith
  obtain ⟨C₁, hC₁, hs⟩ := hsrc (A + 1) (by linarith)
  obtain ⟨K₁, hK₁, hm⟩ := exists_div_log_rpow_le (A := A + 1) (by linarith)
  obtain ⟨K₂, hK₂, hp⟩ :=
    exists_polylog_le_rpow (B := A + 4) (δ := 1 - η) (by linarith) (by linarith)
  refine ⟨8 * (C₁ * K₁) + 40 * K₂, by positivity, fun N Q hN hQ ↦ ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog2 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hl2 := Real.log_two_gt_d9
  set ℓ : ℝ := 2 + Real.log N with hℓ
  have hℓ2 : 2 ≤ ℓ := by rw [hℓ]; linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hNη0 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hN0.le η
  have hNη1 : 1 ≤ (N : ℝ) ^ η := Real.one_le_rpow hN1 hη0.le
  have h2η : (2 : ℝ) ^ η ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hη1.le
    rwa [Real.rpow_one] at this
  have hQ2 : (Q : ℝ) ≤ 2 * (N : ℝ) ^ η := by
    calc (Q : ℝ) ≤ ((N : ℝ) + 1) ^ θ := hQ
      _ ≤ (2 * (N : ℝ)) ^ θ := Real.rpow_le_rpow (by positivity) (by linarith) hθ.le
      _ ≤ (2 * (N : ℝ)) ^ η := Real.rpow_le_rpow_of_exponent_le (by linarith) hθη
      _ = 2 ^ η * (N : ℝ) ^ η := Real.mul_rpow (by norm_num) hN0.le
      _ ≤ 2 * (N : ℝ) ^ η := mul_le_mul_of_nonneg_right h2η hNη0
  have hQN : Q ≤ N + 1 := by
    have h1 : ((N : ℝ) + 1) ^ θ ≤ ((N : ℝ) + 1) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (hθθ'.le.trans hθ'1)
    rw [Real.rpow_one] at h1
    exact_mod_cast hQ.trans h1
  set M : ℝ := C₁ * K₁ * N / Real.log N ^ (A + 1) + 20 * ℓ ^ 3 * (N : ℝ) ^ η with hM
  have hM1 : 0 ≤ C₁ * K₁ * N / Real.log N ^ (A + 1) := by positivity
  have hM2 : 0 ≤ 20 * ℓ ^ 3 * (N : ℝ) ^ η := by positivity
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  have hS : ∀ n : ℕ, 2 ≤ n → n ≤ N → ∑ q ∈ Icc 1 Q, E₁ n q ≤ M := by
    intro n hn hnN
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnNR : (n : ℝ) ≤ N := by exact_mod_cast hnN
    by_cases hP : Q ≤ ⌊(n : ℝ) ^ θ'⌋₊ ∧ 2 < n
    · calc ∑ q ∈ Icc 1 Q, E₁ n q ≤ ∑ q ∈ Icc 1 ⌊(n : ℝ) ^ θ'⌋₊, E₁ n q :=
            sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hP.1) fun q _ _ ↦ h1nn n q
        _ ≤ C₁ * n / Real.log n ^ (A + 1) := hs n hP.2
        _ = C₁ * (n / Real.log n ^ (A + 1)) := by ring
        _ ≤ C₁ * (K₁ * N / Real.log N ^ (A + 1)) :=
            mul_le_mul_of_nonneg_left (hm n N hnR hnNR) hC₁.le
        _ = C₁ * K₁ * N / Real.log N ^ (A + 1) := by ring
        _ ≤ M := by rw [hM]; linarith
    · have hn2 : (n : ℝ) ≤ 2 * (N : ℝ) ^ η := by
        rcases eq_or_lt_of_le hn with h2 | h2
        · rw [← h2]; push_cast; linarith
        · have hlt : ⌊(n : ℝ) ^ θ'⌋₊ < Q := by
            by_contra hc; exact hP ⟨not_lt.1 hc, h2⟩
          have h1 : (n : ℝ) ^ θ' < Q := (Nat.floor_lt (by positivity)).1 hlt
          have h3 : (n : ℝ) ^ θ' < (2 * (N : ℝ)) ^ θ :=
            h1.trans_le (hQ.trans (Real.rpow_le_rpow (by positivity) (by linarith) hθ.le))
          have h4 : ((n : ℝ) ^ θ') ^ (1 / θ') < ((2 * (N : ℝ)) ^ θ) ^ (1 / θ') :=
            Real.rpow_lt_rpow (by positivity) h3 (by positivity)
          rw [← Real.rpow_mul (Nat.cast_nonneg n),
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)),
            mul_one_div_cancel hθ'0.ne', Real.rpow_one, mul_one_div, ← hη,
            Real.mul_rpow (by norm_num) hN0.le] at h4
          nlinarith
      calc ∑ q ∈ Icc 1 Q, E₁ n q ≤ 5 * ℓ ^ 3 * (n + Q) := htriv n N Q hn hnN hQN
        _ ≤ 5 * ℓ ^ 3 * (2 * (N : ℝ) ^ η + 2 * (N : ℝ) ^ η) := by gcongr
        _ = 20 * ℓ ^ 3 * (N : ℝ) ^ η := by ring
        _ ≤ M := by rw [hM]; linarith
  have hsum : ∑ q ∈ Icc 1 Q, E₂ N q ≤ 2 * ℓ * M := by
    calc ∑ q ∈ Icc 1 Q, E₂ N q
        ≤ ∑ q ∈ Icc 1 Q, (α N * E₁ N q + ∑ n ∈ Ico 2 N, w n * E₁ n q) :=
          sum_le_sum fun q hq ↦ hAbel N q hN (mem_Icc.1 hq).1
      _ = α N * ∑ q ∈ Icc 1 Q, E₁ N q + ∑ n ∈ Ico 2 N, w n * ∑ q ∈ Icc 1 Q, E₁ n q := by
          rw [sum_add_distrib, ← mul_sum, sum_comm]
          simp only [mul_sum]
      _ ≤ α N * M + ∑ n ∈ Ico 2 N, w n * M := by
          refine add_le_add (mul_le_mul_of_nonneg_left (hS N hN le_rfl) (hα N hN))
            (sum_le_sum fun n hn ↦ ?_)
          rw [mem_Ico] at hn
          exact mul_le_mul_of_nonneg_left (hS n hn.1 hn.2.le) (hw n hn.1)
      _ = (α N + ∑ n ∈ Ico 2 N, w n) * M := by rw [add_mul, sum_mul]
      _ ≤ 2 * ℓ * M := mul_le_mul_of_nonneg_right (htot N hN) hM0
  have hlogA : 0 < Real.log N ^ A := Real.rpow_pos_of_pos hlogN A
  have e1 : Real.log N ^ (A + 1) = Real.log N ^ A * Real.log N :=
    Real.rpow_add_one hlogN.ne' A
  have p1 : 2 * ℓ * (C₁ * K₁ * N / Real.log N ^ (A + 1)) ≤
      8 * (C₁ * K₁) * N / Real.log N ^ A := by
    rw [e1, mul_div_assoc', div_le_div_iff₀ (by positivity) hlogA]
    have h4 : ℓ ≤ 4 * Real.log N := by rw [hℓ]; linarith
    have hpos : 0 ≤ C₁ * K₁ * N * Real.log N ^ A := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  have p2 : 2 * ℓ * (20 * ℓ ^ 3 * (N : ℝ) ^ η) ≤ 40 * K₂ * N / Real.log N ^ A := by
    have h := hp N hN1
    rw [← hℓ] at h
    have e2 : ℓ ^ (A + 4) = ℓ ^ A * ℓ ^ (4 : ℕ) := by
      rw [Real.rpow_add hℓ0, ← Real.rpow_natCast]; norm_num
    have e3 : (N : ℝ) ^ (1 - η) * (N : ℝ) ^ η = N := by
      rw [← Real.rpow_add hN0]; simp
    have hℓA : Real.log N ^ A ≤ ℓ ^ A :=
      Real.rpow_le_rpow hlogN.le (by rw [hℓ]; linarith) hA.le
    rw [le_div_iff₀ hlogA]
    calc 2 * ℓ * (20 * ℓ ^ 3 * (N : ℝ) ^ η) * Real.log N ^ A
        ≤ 2 * ℓ * (20 * ℓ ^ 3 * (N : ℝ) ^ η) * ℓ ^ A := by gcongr
      _ = 40 * (ℓ ^ A * ℓ ^ (4 : ℕ)) * (N : ℝ) ^ η := by ring
      _ ≤ 40 * (K₂ * (N : ℝ) ^ (1 - η)) * (N : ℝ) ^ η := by rw [← e2]; gcongr
      _ = 40 * K₂ * ((N : ℝ) ^ (1 - η) * (N : ℝ) ^ η) := by ring
      _ = 40 * K₂ * N := by rw [e3]
  calc ∑ q ∈ Icc 1 Q, E₂ N q ≤ 2 * ℓ * M := hsum
    _ = 2 * ℓ * (C₁ * K₁ * N / Real.log N ^ (A + 1)) +
        2 * ℓ * (20 * ℓ ^ 3 * (N : ℝ) ^ η) := by rw [hM]; ring
    _ ≤ 8 * (C₁ * K₁) * N / Real.log N ^ A + 40 * K₂ * N / Real.log N ^ A :=
        add_le_add p1 p2
    _ = (8 * (C₁ * K₁) + 40 * K₂) * N / Real.log N ^ A := by ring

/-! ### The two directions -/

theorem EHLevelTheta.mono {θ θ' : ℝ} (h : θ' ≤ θ) (hθ : EHLevelTheta θ) : EHLevelTheta θ' := by
  intro A hA
  obtain ⟨C, hC, hb⟩ := hθ A hA
  refine ⟨C, hC, fun x hx ↦ le_trans ?_ (hb x hx)⟩
  exact sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right (Nat.floor_le_floor (rpow_le_rpow_of_exponent_le (by linarith) h)))
    fun q _ _ ↦ ETheta_nonneg x q

/-- `E_ϑ(x; q)` depends only on `⌊x⌋`. -/
theorem ETheta_floor (x : ℝ) (q : ℕ) : ETheta x q = ETheta (⌊x⌋₊ : ℝ) q := by
  simp only [ETheta, thetaMod, Nat.floor_natCast, ← Chebyshev.theta_eq_theta_coe_floor]

/-- **From the `ϑ` form to the `π` form**, with an arbitrarily small loss in the level. -/
theorem ehLevel_of_ehLevelTheta {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') (hθ'1 : θ' ≤ 1)
    (h : EHLevelTheta θ') : EHLevel θ := by
  intro A hA
  have htot : ∀ N : ℕ, 2 ≤ N → 1 / Real.log N +
      ∑ n ∈ Ico 2 N, (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
        2 * (2 + Real.log N) := by
    intro N hN
    have h1 := sum_Ico_two_sub (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) hN
    beta_reduce at h1
    rw [h1]
    have h2 : (1 : ℝ) / Real.log ((2 : ℕ) : ℝ) ≤ 2 := by
      rw [Nat.cast_ofNat, div_le_iff₀ (Real.log_pos (by norm_num))]
      linarith [Real.log_two_gt_d9]
    have := log_natCast_pos hN
    linarith
  have htriv : ∀ n N Q : ℕ, 2 ≤ n → n ≤ N → Q ≤ N + 1 →
      ∑ q ∈ Icc 1 Q, ETheta n q ≤ 5 * (2 + Real.log N) ^ 3 * (n + Q) := by
    intro n N Q hn hnN hQ
    refine (sum_le_sum fun q hq ↦ ETheta_le_trivial n (mem_Icc.1 hq).1).trans ?_
    refine sum_trivial_le (by omega) hQ (Real.log_natCast_nonneg n) ?_
    have : Real.log n ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnN)
    linarith
  have hsrc : ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ n : ℕ, 2 < n →
      ∑ q ∈ Icc 1 ⌊(n : ℝ) ^ θ'⌋₊, ETheta n q ≤ C * n / Real.log n ^ A := by
    intro A hA
    obtain ⟨C, hC, hb⟩ := h A hA
    exact ⟨C, hC, fun n hn ↦ hb n (by exact_mod_cast hn)⟩
  obtain ⟨C, hC, hb⟩ := transfer (E₁ := fun n q ↦ ETheta n q) (E₂ := fun N q ↦ E N q)
    (α := fun N ↦ 1 / Real.log N)
    (w := fun n ↦ 1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ))
    hθ hθθ' hθ'1 (fun n q ↦ ETheta_nonneg n q)
    (fun N hN ↦ by have := log_natCast_pos hN; positivity)
    (fun n hn ↦ invLog_weight_nonneg hn) htot (fun N q hN hq ↦ E_le_ETheta hN hq)
    htriv hsrc hA
  refine ⟨C, hC, fun x hx ↦ hb x ⌊(x : ℝ) ^ θ⌋₊ (by omega) ?_⟩
  exact (Nat.floor_le (by positivity)).trans
    (Real.rpow_le_rpow (Nat.cast_nonneg x) (by linarith) hθ.le)

/-- **From the `π` form to the `ϑ` form**, with an arbitrarily small loss in the level. -/
theorem ehLevelTheta_of_ehLevel {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') (hθ'1 : θ' ≤ 1)
    (h : EHLevel θ') : EHLevelTheta θ := by
  intro A hA
  have htot : ∀ N : ℕ, 2 ≤ N → Real.log N +
      ∑ n ∈ Ico 2 N, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) ≤ 2 * (2 + Real.log N) := by
    intro N hN
    have h1 := sum_Ico_two_sub (fun n : ℕ ↦ -Real.log (n : ℝ)) hN
    beta_reduce at h1
    have h2 : ∑ n ∈ Ico 2 N, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) =
        ∑ n ∈ Ico 2 N, (-Real.log n - -Real.log ((n + 1 : ℕ) : ℝ)) :=
      sum_congr rfl fun _ _ ↦ by ring
    rw [h2, h1, Nat.cast_ofNat]
    have := log_natCast_pos hN
    have := Real.log_two_gt_d9
    linarith
  have htriv : ∀ n N Q : ℕ, 2 ≤ n → n ≤ N → Q ≤ N + 1 →
      ∑ q ∈ Icc 1 Q, E n q ≤ 5 * (2 + Real.log N) ^ 3 * (n + Q) := by
    intro n N Q hn hnN hQ
    refine (sum_le_sum fun q hq ↦ E_le_trivial n (mem_Icc.1 hq).1).trans ?_
    refine sum_trivial_le (by omega) hQ zero_le_one ?_
    have : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    linarith
  obtain ⟨C, hC, hb⟩ := transfer (E₁ := fun n q ↦ E n q) (E₂ := fun N q ↦ ETheta N q)
    (α := fun N ↦ Real.log N)
    (w := fun n ↦ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n)
    hθ hθθ' hθ'1 (fun n q ↦ E_nonneg n q)
    (fun N hN ↦ (log_natCast_pos hN).le)
    (fun n hn ↦ log_weight_nonneg hn) htot (fun N q hN hq ↦ ETheta_le_E hN hq)
    htriv h hA
  obtain ⟨K, hK, hm⟩ := exists_div_log_rpow_le hA
  refine ⟨C * K, by positivity, fun x hx ↦ ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by linarith
  set N : ℕ := ⌊x⌋₊ with hNdef
  have hN : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx.le)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hxN : x ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one x).le
  have hQ : ((⌊x ^ θ⌋₊ : ℕ) : ℝ) ≤ ((N : ℝ) + 1) ^ θ :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow hx0 hxN hθ.le)
  calc ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, ETheta x q = ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, ETheta N q :=
        sum_congr rfl fun q _ ↦ ETheta_floor x q
    _ ≤ C * N / Real.log N ^ A := hb N ⌊x ^ θ⌋₊ hN hQ
    _ = C * (N / Real.log N ^ A) := by ring
    _ ≤ C * (K * x / Real.log x ^ A) :=
        mul_le_mul_of_nonneg_left (hm N x (by exact_mod_cast hN) hNx) hC.le
    _ = C * K * x / Real.log x ^ A := by ring

/-! ### The conjecture -/

/-- **The `π` form of the Elliott–Halberstam conjecture is equivalent to the `ϑ` form.** -/
theorem elliottHalberstamConjecture_iff_theta :
    ElliottHalberstamConjecture ↔ ElliottHalberstamConjectureTheta := by
  constructor
  · intro h θ hθ
    have h1 : max θ (1 / 2) < 1 := max_lt hθ (by norm_num)
    have h2 : (0 : ℝ) < max θ (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    exact (ehLevelTheta_of_ehLevel (θ' := (max θ (1 / 2) + 1) / 2) h2 (by linarith)
      (by linarith) (h _ (by linarith))).mono (le_max_left _ _)
  · intro h θ hθ
    have h1 : max θ (1 / 2) < 1 := max_lt hθ (by norm_num)
    have h2 : (0 : ℝ) < max θ (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    exact (ehLevel_of_ehLevelTheta (θ' := (max θ (1 / 2) + 1) / 2) h2 (by linarith)
      (by linarith) (h _ (by linarith))).mono (le_max_left _ _)

/-- **The `π` form of the Elliott–Halberstam conjecture is equivalent to the `ψ` form.** -/
theorem elliottHalberstamConjecture_iff_psi :
    ElliottHalberstamConjecture ↔ ElliottHalberstamConjecturePsi :=
  elliottHalberstamConjecture_iff_theta.trans elliottHalberstamConjecturePsi_iff_theta.symm

/-- The same equivalence for the Bombieri–Vinogradov range `θ < 1/2`: the `π` form of the
Bombieri–Vinogradov statement is equivalent to its `ψ` form. -/
theorem bombieriVinogradovStatement_iff_psi :
    BombieriVinogradovStatement ↔ BombieriVinogradovStatementPsi := by
  constructor
  · intro h θ hθ
    have h1 : max θ (1 / 4) < 1 / 2 := max_lt hθ (by norm_num)
    have h2 : (0 : ℝ) < max θ (1 / 4) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    refine (ehLevelPsi_iff_ehLevelTheta (by linarith)).2 ?_
    exact (ehLevelTheta_of_ehLevel (θ' := (max θ (1 / 4) + 1 / 2) / 2) h2 (by linarith)
      (by linarith) (h _ (by linarith))).mono (le_max_left _ _)
  · intro h θ hθ
    have h1 : max θ (1 / 4) < 1 / 2 := max_lt hθ (by norm_num)
    have h2 : (0 : ℝ) < max θ (1 / 4) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have h3 : EHLevelTheta ((max θ (1 / 4) + 1 / 2) / 2) :=
      (ehLevelPsi_iff_ehLevelTheta (by linarith)).1 (h _ (by linarith))
    exact (ehLevel_of_ehLevelTheta h2 (by linarith) (by linarith) h3).mono (le_max_left _ _)

end ElliottHalberstam
