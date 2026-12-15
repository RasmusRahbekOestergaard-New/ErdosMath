/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Discrete
import Young.Hybrid.Gaussian

/-!
# The hybrid large sieve for the family `χθ`

`∫_{−T}^{T} ∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} |∑_{n ≤ N} c_n χθ(n) n^{it}|² dt
   ≪ (1 + log T) (Q²kT + N) ∑ |c_n|²`

(`hybridLargeSieve`). The proof: the Gaussian form of Gallagher's lemma (`kernel_identity`) turns the
`t`-integral into an `x`-integral of sums `∑_n c_n χθ(n) e^{−a(x − log n)²}`; for each `x` the terms
with `|x − log n| ≤ h` lie in an interval of length `≪ hN` and get the large sieve for the family
(`largeSieve_family`) with that length, and the others are damped by `e^{−a h²}`.
-/

open Finset ElliottHalberstam MeasureTheory

namespace Young.Hybrid

/-! ### Sums over the family -/

open scoped Classical in
/-- `∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} f(q, χ, θ)`. -/
noncomputable def famSum (Q k : ℕ)
    (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ) : ℝ :=
  ∑ q ∈ (Icc 1 Q).filter (fun q ↦ Nat.Coprime q k), (q : ℝ) / q.totient *
    ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∑ θ : DirichletCharacter ℂ k, f q χ θ

variable {Q k : ℕ}

theorem famSum_mono {f g : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ}
    (h : ∀ q χ θ, f q χ θ ≤ g q χ θ) : famSum Q k f ≤ famSum Q k g := by
  unfold famSum
  gcongr with q _ χ _ θ
  -- (q is used by `h`)
  exact h q χ θ

theorem famSum_nonneg {f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ}
    (h : ∀ q χ θ, 0 ≤ f q χ θ) : 0 ≤ famSum Q k f := by
  unfold famSum
  refine sum_nonneg fun q _ ↦ mul_nonneg (by positivity) (sum_nonneg fun χ _ ↦
    sum_nonneg fun θ _ ↦ h q χ θ)

theorem famSum_add (f g : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ) :
    famSum Q k (fun q χ θ ↦ f q χ θ + g q χ θ) = famSum Q k f + famSum Q k g := by
  unfold famSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun χ _ ↦ ?_
  rw [← sum_add_distrib]

theorem famSum_const_mul (c : ℝ)
    (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ) :
    famSum Q k (fun q χ θ ↦ c * f q χ θ) = c * famSum Q k f := by
  unfold famSum
  rw [mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun χ _ ↦ ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun θ _ ↦ ?_
  ring

theorem integral_famSum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → α → ℝ}
    (hf : ∀ q χ θ, Integrable (f q χ θ) μ) :
    ∫ x, famSum Q k (fun q χ θ ↦ f q χ θ x) ∂μ = famSum Q k (fun q χ θ ↦ ∫ x, f q χ θ x ∂μ) := by
  unfold famSum
  rw [integral_finsetSum _ fun q _ ↦ ((integrable_finsetSum _ fun χ _ ↦
    integrable_finsetSum _ fun θ _ ↦ hf q χ θ).const_mul _)]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum _ fun χ _ ↦ integrable_finsetSum _ fun θ _ ↦ hf q χ θ]
  congr 1
  refine sum_congr rfl fun χ _ ↦ ?_
  rw [integral_finsetSum _ fun θ _ ↦ hf q χ θ]

theorem integrable_famSum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → α → ℝ}
    (hf : ∀ q χ θ, Integrable (f q χ θ) μ) :
    Integrable (fun x ↦ famSum Q k (fun q χ θ ↦ f q χ θ x)) μ := by
  unfold famSum
  exact integrable_finsetSum _ fun q _ ↦ ((integrable_finsetSum _ fun χ _ ↦
    integrable_finsetSum _ fun θ _ ↦ hf q χ θ).const_mul _)

/-! ### The large sieve for coefficients supported in an interval -/

/-- The large sieve for the family, for coefficients supported in `[M, M + L)`. -/
theorem largeSieve_family_interval (hQ : 1 ≤ Q) (hk : 1 ≤ k) (M L : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, M ≤ n ∧ n < M + L) (b : ℕ → ℂ) :
    famSum Q k (fun q χ θ ↦ ‖∑ n ∈ s, b n * χ n * θ n‖ ^ 2) ≤
      (4 * L + 5 * ((Q : ℝ) ^ 2 * k) + 4) * ∑ n ∈ s, ‖b n‖ ^ 2 := by
  classical
  set a : ℕ → ℂ := fun i ↦ if M + i ∈ s then b (M + i) else 0 with ha
  have hsub : s ⊆ (range L).image (M + ·) := by
    intro n hn
    obtain ⟨h1, h2⟩ := hs n hn
    exact mem_image.2 ⟨n - M, mem_range.2 (by omega), by omega⟩
  have hinj : Set.InjOn (M + ·) (range L : Set ℕ) := fun i _ j _ h ↦ by simpa using h
  have reindexC : ∀ (f : ℕ → ℂ),
      ∑ n ∈ s, f n = ∑ i ∈ range L, if M + i ∈ s then f (M + i) else 0 := by
    intro f
    rw [← sum_image (f := fun n ↦ if n ∈ s then f n else 0) hinj, ← sum_filter]
    congr 1
    ext n
    simp only [mem_filter]
    exact ⟨fun h ↦ ⟨hsub h, h⟩, fun h ↦ h.2⟩
  have reindexR : ∀ (f : ℕ → ℝ),
      ∑ n ∈ s, f n = ∑ i ∈ range L, if M + i ∈ s then f (M + i) else 0 := by
    intro f
    rw [← sum_image (f := fun n ↦ if n ∈ s then f n else 0) hinj, ← sum_filter]
    congr 1
    ext n
    simp only [mem_filter]
    exact ⟨fun h ↦ ⟨hsub h, h⟩, fun h ↦ h.2⟩
  have h := largeSieve_family hQ hk (M : ℤ) L a
  have e1 : ∀ q (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k),
      ∑ i ∈ range L, a i * χ ((M + i : ℤ) : ZMod q) * θ ((M + i : ℤ) : ZMod k) =
        ∑ n ∈ s, b n * χ n * θ n := by
    intro q χ θ
    rw [reindexC (fun n ↦ b n * χ n * θ n)]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [ha]
    split_ifs <;> push_cast <;> simp
  have e2 : ∑ i ∈ range L, ‖a i‖ ^ 2 = ∑ n ∈ s, ‖b n‖ ^ 2 := by
    rw [reindexR (fun n ↦ ‖b n‖ ^ 2)]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [ha]
    split_ifs <;> simp
  simp_rw [e1, e2] at h
  exact h

/-! ### The pointwise bound in `x` -/

/-- The Gaussian weight `e^{−a(x − log n)²}`. -/
noncomputable def gw (a x : ℝ) (n : ℕ) : ℝ := Real.exp (-a * (x - Real.log n) ^ 2)

theorem gw_pos (a x : ℝ) (n : ℕ) : 0 < gw a x n := Real.exp_pos _

theorem gw_le_one {a : ℝ} (ha : 0 ≤ a) (x : ℝ) (n : ℕ) : gw a x n ≤ 1 := by
  unfold gw; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (x - Real.log n)]

theorem gw_sq_le_of_far {a h x : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : ¬ |x - Real.log n| ≤ h)
    (hh : 0 ≤ h) : gw a x n ^ 2 ≤ Real.exp (-a * h ^ 2) * gw a x n := by
  unfold gw
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have : h ^ 2 ≤ (x - Real.log n) ^ 2 := by
    rw [← sq_abs (x - Real.log n)]; exact pow_le_pow_left₀ hh (not_le.1 hn).le 2
  nlinarith

theorem norm_add_sq_le' (u v : ℂ) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := norm_add_le u v
  have h2 : 0 ≤ ‖u + v‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- For each `x`, the family sum of `|∑_n c_n χθ(n) e^{−a(x − log n)²}|²` is at most
`∑_n |c_n|² (A w_n² + B e^{−a h²} w_n)`, `w_n = e^{−a(x − log n)²}`, with
`A = 2(4(N(e^{2h} − 1) + 1) + 5Q²k + 4)` (terms with `|x − log n| ≤ h`, an interval of length
`≤ N(e^{2h} − 1) + 1`) and `B = 2(4N + 5Q²k + 4)` (the others). -/
theorem pointwise_bound (hQ : 1 ≤ Q) (hk : 1 ≤ k) (N : ℕ) (c : ℕ → ℂ) {a h : ℝ} (ha : 0 ≤ a)
    (hh : 0 ≤ h) (x : ℝ) :
    famSum Q k (fun q χ θ ↦ ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ)‖ ^ 2) ≤
      ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 *
        (2 * (4 * (N * (Real.exp (2 * h) - 1) + 1) + 5 * ((Q : ℝ) ^ 2 * k) + 4) * gw a x n ^ 2 +
          2 * (4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4) * Real.exp (-a * h ^ 2) * gw a x n) := by
  classical
  set near := (Icc 1 N).filter (fun n : ℕ ↦ |x - Real.log n| ≤ h) with hnear
  set far := (Icc 1 N).filter (fun n : ℕ ↦ ¬ |x - Real.log n| ≤ h) with hfar
  set b : ℕ → ℂ := fun n ↦ c n * (gw a x n : ℂ) with hb
  have hsplit : ∀ q (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k),
      ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ)‖ ^ 2 ≤
        2 * ‖∑ n ∈ near, b n * χ n * θ n‖ ^ 2 + 2 * ‖∑ n ∈ far, b n * χ n * θ n‖ ^ 2 := by
    intro q χ θ
    have : ∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ) =
        ∑ n ∈ near, b n * χ n * θ n + ∑ n ∈ far, b n * χ n * θ n := by
      rw [hnear, hfar, sum_filter_add_sum_filter_not]
      refine sum_congr rfl fun n _ ↦ ?_
      simp only [hb]; ring
    rw [this]; exact norm_add_sq_le' _ _
  -- the near terms lie in an interval of length `⌊N(e^{2h} − 1)⌋ + 1`
  set M : ℕ := ⌈Real.exp (x - h)⌉₊ with hM
  set L : ℕ := ⌊(N : ℝ) * (Real.exp (2 * h) - 1)⌋₊ + 1 with hL
  have hE : 0 ≤ Real.exp (2 * h) - 1 := by
    have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * h); linarith
  have hnearI : ∀ n ∈ near, M ≤ n ∧ n < M + L := by
    intro n hn
    rw [hnear, mem_filter, mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hx⟩ := hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [abs_le] at hx
    have hlo : Real.exp (x - h) ≤ n := by
      rw [← Real.exp_log hn0]; exact Real.exp_le_exp.2 (by linarith)
    have hhi : (n : ℝ) ≤ Real.exp (x + h) := by
      rw [← Real.exp_log hn0]; exact Real.exp_le_exp.2 (by linarith)
    have hMn : M ≤ n := Nat.ceil_le.2 hlo
    refine ⟨hMn, ?_⟩
    have hMr : Real.exp (x - h) ≤ M := Nat.le_ceil _
    have key : ((n - M : ℕ) : ℝ) ≤ (N : ℝ) * (Real.exp (2 * h) - 1) := by
      rw [Nat.cast_sub hMn]
      have e1 : Real.exp (x + h) = Real.exp (x - h) * Real.exp (2 * h) := by
        rw [← Real.exp_add]; ring_nf
      have hNr : (n : ℝ) ≤ N := by exact_mod_cast hnN
      calc (n : ℝ) - M ≤ Real.exp (x + h) - Real.exp (x - h) := by linarith
        _ = Real.exp (x - h) * (Real.exp (2 * h) - 1) := by rw [e1]; ring
        _ ≤ n * (Real.exp (2 * h) - 1) := mul_le_mul_of_nonneg_right hlo hE
        _ ≤ N * (Real.exp (2 * h) - 1) := mul_le_mul_of_nonneg_right hNr hE
    have := Nat.le_floor key
    omega
  have hfarI : ∀ n ∈ far, 1 ≤ n ∧ n < 1 + N := by
    intro n hn
    rw [hfar, mem_filter, mem_Icc] at hn
    omega
  have hnearS := largeSieve_family_interval hQ hk M L near hnearI b
  have hfarS := largeSieve_family_interval hQ hk 1 N far hfarI b
  have hLr : (L : ℝ) ≤ N * (Real.exp (2 * h) - 1) + 1 := by
    rw [hL]; push_cast
    have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) hE)
    linarith
  have hnb : ∑ n ∈ near, ‖b n‖ ^ 2 ≤ ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * gw a x n ^ 2 := by
    calc ∑ n ∈ near, ‖b n‖ ^ 2 = ∑ n ∈ near, ‖c n‖ ^ 2 * gw a x n ^ 2 := by
          refine sum_congr rfl fun n _ ↦ ?_
          simp only [hb, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (gw_pos a x n)]; ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
  have hfb : ∑ n ∈ far, ‖b n‖ ^ 2 ≤
      ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * (Real.exp (-a * h ^ 2) * gw a x n) := by
    calc ∑ n ∈ far, ‖b n‖ ^ 2 ≤ ∑ n ∈ far, ‖c n‖ ^ 2 * (Real.exp (-a * h ^ 2) * gw a x n) := by
          refine sum_le_sum fun n hn ↦ ?_
          have hfn := (mem_filter.1 hn).2
          simp only [hb, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (gw_pos a x n), mul_pow]
          exact mul_le_mul_of_nonneg_left (gw_sq_le_of_far ha hfn hh) (by positivity)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ ↦
          mul_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le (gw_pos a x n).le)
  have hA0 : (0 : ℝ) ≤ 4 * L + 5 * ((Q : ℝ) ^ 2 * k) + 4 := by positivity
  have hB0 : (0 : ℝ) ≤ 4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4 := by positivity
  calc famSum Q k (fun q χ θ ↦ ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ)‖ ^ 2)
      ≤ famSum Q k (fun q χ θ ↦ 2 * ‖∑ n ∈ near, b n * χ n * θ n‖ ^ 2 +
          2 * ‖∑ n ∈ far, b n * χ n * θ n‖ ^ 2) := famSum_mono hsplit
    _ = 2 * famSum Q k (fun q χ θ ↦ ‖∑ n ∈ near, b n * χ n * θ n‖ ^ 2) +
          2 * famSum Q k (fun q χ θ ↦ ‖∑ n ∈ far, b n * χ n * θ n‖ ^ 2) := by
        rw [famSum_add, famSum_const_mul, famSum_const_mul]
    _ ≤ 2 * ((4 * L + 5 * ((Q : ℝ) ^ 2 * k) + 4) * ∑ n ∈ near, ‖b n‖ ^ 2) +
          2 * ((4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4) * ∑ n ∈ far, ‖b n‖ ^ 2) := by
        gcongr
    _ ≤ 2 * ((4 * (N * (Real.exp (2 * h) - 1) + 1) + 5 * ((Q : ℝ) ^ 2 * k) + 4) *
            ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * gw a x n ^ 2) +
          2 * ((4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4) *
            ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * (Real.exp (-a * h ^ 2) * gw a x n)) := by
        gcongr
    _ = _ := by
        rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun n _ ↦ ?_
        ring

/-! ### Integrating over `x` -/

open Complex in
theorem natCast_cpow_eq {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ ((t : ℂ) * I) = cexp ((t * Real.log n : ℝ) * I) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast (by omega : n ≠ 0)), ← natCast_log]
  congr 1; push_cast; ring

theorem gw_sq (a x : ℝ) (n : ℕ) :
    gw a x n ^ 2 = Real.exp (-(2 * a) * (x - Real.log n) ^ 2) := by
  unfold gw; rw [sq, ← Real.exp_add]; congr 1; ring

theorem integrable_gw {a : ℝ} (ha : 0 < a) (n : ℕ) : Integrable (fun x ↦ gw a x n) :=
  (integrable_exp_neg_mul_sq ha).comp_sub_right (Real.log n)

theorem integral_gw {a : ℝ} (n : ℕ) : ∫ x, gw a x n = Real.sqrt (Real.pi / a) := by
  unfold gw
  rw [integral_sub_right_eq_self (fun y ↦ Real.exp (-a * y ^ 2)) (Real.log n), integral_gaussian]

theorem integrable_gw_sq {a : ℝ} (ha : 0 < a) (n : ℕ) : Integrable (fun x ↦ gw a x n ^ 2) := by
  simp_rw [gw_sq]
  exact (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * a)).comp_sub_right (Real.log n)

theorem integral_gw_sq (a : ℝ) (n : ℕ) : ∫ x, gw a x n ^ 2 = Real.sqrt (Real.pi / (2 * a)) := by
  simp_rw [gw_sq]
  rw [integral_sub_right_eq_self (fun y ↦ Real.exp (-(2 * a) * y ^ 2)) (Real.log n),
    integral_gaussian]

/-- On `|t| ≤ T ≤ T'/2` the kernel `e^{−π t²/T'²}` is at least `1/3`. -/
theorem intervalIntegral_le_kernel {T T' : ℝ} (hT : 0 ≤ T) (hTT : 2 * T ≤ T') (hT' : 0 < T')
    (f : ℝ → ℂ) (hf : Continuous f)
    (hint : Integrable (fun t : ℝ ↦ Real.exp (-(Real.pi / T' ^ 2) * t ^ 2) * ‖f t‖ ^ 2)) :
    ∫ t in -T..T, ‖f t‖ ^ 2 ≤
      3 * ∫ t : ℝ, Real.exp (-(Real.pi / T' ^ 2) * t ^ 2) * ‖f t‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]
  have hcont : Continuous fun t ↦ ‖f t‖ ^ 2 := by fun_prop
  have hpt : ∀ t ∈ Set.Ioc (-T) T,
      ‖f t‖ ^ 2 ≤ 3 * (Real.exp (-(Real.pi / T' ^ 2) * t ^ 2) * ‖f t‖ ^ 2) := by
    intro t ht
    have ht2 : t ^ 2 ≤ T ^ 2 := by
      rw [← sq_abs t, ← sq_abs T]; exact pow_le_pow_left₀ (abs_nonneg _)
        (by rw [abs_of_nonneg hT, abs_le]; exact ⟨ht.1.le, ht.2⟩) 2
    have h1 : Real.pi / T' ^ 2 * t ^ 2 ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      have := Real.pi_lt_d2
      nlinarith
    have h2 : Real.exp (-1) ≤ Real.exp (-(Real.pi / T' ^ 2) * t ^ 2) :=
      Real.exp_le_exp.2 (by linarith)
    have h3 : 1 ≤ 3 * Real.exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 1)]
      have := Real.exp_one_lt_d9; linarith
    have h4 : 0 ≤ ‖f t‖ ^ 2 := by positivity
    nlinarith
  calc ∫ t in Set.Ioc (-T) T, ‖f t‖ ^ 2
      ≤ ∫ t in Set.Ioc (-T) T, 3 * (Real.exp (-(Real.pi / T' ^ 2) * t ^ 2) * ‖f t‖ ^ 2) :=
        setIntegral_mono_on ((hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
          (hint.const_mul 3).integrableOn measurableSet_Ioc hpt
    _ ≤ _ := setIntegral_le_integral (hint.const_mul 3)
          (Filter.Eventually.of_forall fun t ↦ by positivity)

/-- The hybrid large sieve with free parameters `T' ≥ 2T` (kernel width) and `h ≥ 0`
(near/far cut). -/
theorem hybrid_aux (hQ : 1 ≤ Q) (hk : 1 ≤ k) (N : ℕ) (c : ℕ → ℂ) {T T' h : ℝ} (hT : 0 ≤ T)
    (hTT : 2 * T ≤ T') (hT' : 0 < T') (hh : 0 ≤ h) :
    famSum Q k (fun q χ θ ↦ ∫ t in -T..T,
        ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
      3 * T' * (2 * (4 * (N * (Real.exp (2 * h) - 1) + 1) + 5 * ((Q : ℝ) ^ 2 * k) + 4) +
        Real.sqrt 2 * (2 * (4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4)) *
          Real.exp (-(T' ^ 2 / (2 * Real.pi)) * h ^ 2)) * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by
  set a : ℝ := T' ^ 2 / (2 * Real.pi) with ha_def
  have ha : 0 < a := by positivity
  set A : ℝ := 2 * (4 * (N * (Real.exp (2 * h) - 1) + 1) + 5 * ((Q : ℝ) ^ 2 * k) + 4) with hA
  set B : ℝ := 2 * (4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4) * Real.exp (-a * h ^ 2) with hB
  have hE : 0 ≤ Real.exp (2 * h) - 1 := by
    have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * h); linarith
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  set d : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℕ → ℂ :=
    fun q χ θ n ↦ c n * χ n * θ n with hd
  have hS : ∀ q (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k) (t : ℝ),
      ∑ n ∈ Icc 1 N, c n * χ n * θ n * (n : ℂ) ^ ((t : ℂ) * Complex.I) =
        expSum (Icc 1 N) (d q χ θ) (fun n ↦ Real.log n) t := by
    intro q χ θ t
    unfold expSum
    refine sum_congr rfl fun n hn ↦ ?_
    rw [natCast_cpow_eq (mem_Icc.1 hn).1]
  have hG : ∀ q (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k) (x : ℝ),
      gaussSum' (Icc 1 N) (d q χ θ) (fun n ↦ Real.log n) a x =
        ∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ) := fun _ _ _ _ ↦ rfl
  have step1 : ∀ q (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k),
      ∫ t in -T..T, ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
        3 * (T' ^ 2 / Real.pi) *
          ∫ x, ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ)‖ ^ 2 := by
    intro q χ θ
    simp_rw [hS]
    have hcont : Continuous (expSum (Icc 1 N) (d q χ θ) (fun n ↦ Real.log n)) := by
      unfold expSum; fun_prop
    refine (intervalIntegral_le_kernel hT hTT hT' _ hcont
      (integrable_kernel_expSum _ _ _ hT')).trans (le_of_eq ?_)
    rw [kernel_identity _ _ _ hT', mul_assoc]
    rfl
  have hint : ∀ q (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k),
      Integrable (fun x ↦ ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ)‖ ^ 2) := by
    intro q χ θ
    simp_rw [← hG]
    exact integrable_normSq_gaussSum' _ _ _ ha
  have hterm : ∀ n, Integrable (fun x ↦ ‖c n‖ ^ 2 * (A * gw a x n ^ 2 + B * gw a x n)) :=
    fun n ↦ (((integrable_gw_sq ha n).const_mul A).add
      ((integrable_gw ha n).const_mul B)).const_mul _
  have hRint : Integrable (fun x ↦ ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 *
      (A * gw a x n ^ 2 + B * gw a x n)) :=
    integrable_finsetSum _ fun n _ ↦ hterm n
  have hR : ∫ x, ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * (A * gw a x n ^ 2 + B * gw a x n) =
      ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 *
        (A * Real.sqrt (Real.pi / (2 * a)) + B * Real.sqrt (Real.pi / a)) := by
    rw [integral_finsetSum _ fun n _ ↦ hterm n]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul, integral_add ((integrable_gw_sq ha n).const_mul A)
      ((integrable_gw ha n).const_mul B), integral_const_mul, integral_const_mul,
      integral_gw_sq, integral_gw]
  have hs1 : Real.sqrt (Real.pi / (2 * a)) = Real.pi / T' := by
    rw [show Real.pi / (2 * a) = (Real.pi / T') ^ 2 by rw [ha_def]; field_simp]
    exact Real.sqrt_sq (by positivity)
  have hs2 : Real.sqrt (Real.pi / a) = Real.sqrt 2 * (Real.pi / T') := by
    rw [show Real.pi / a = 2 * (Real.pi / T') ^ 2 by rw [ha_def]; field_simp,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  calc famSum Q k (fun q χ θ ↦ ∫ t in -T..T,
        ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2)
      ≤ famSum Q k (fun q χ θ ↦ 3 * (T' ^ 2 / Real.pi) *
          ∫ x, ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ)‖ ^ 2) := famSum_mono step1
    _ = 3 * (T' ^ 2 / Real.pi) * ∫ x, famSum Q k (fun q χ θ ↦
          ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (gw a x n : ℂ)‖ ^ 2) := by
        rw [famSum_const_mul, integral_famSum hint]
    _ ≤ 3 * (T' ^ 2 / Real.pi) *
          ∫ x, ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 * (A * gw a x n ^ 2 + B * gw a x n) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦
          famSum_nonneg fun _ _ _ ↦ sq_nonneg _) hRint (Filter.Eventually.of_forall fun x ↦ ?_)
        refine (pointwise_bound hQ hk N c ha.le hh x).trans (le_of_eq ?_)
        refine sum_congr rfl fun n _ ↦ ?_
        rw [hA, hB]
    _ = _ := by
        rw [hR, hs1, hs2, mul_sum, mul_sum]
        refine sum_congr rfl fun n _ ↦ ?_
        rw [hA, hB]
        field_simp

/-! ### The hybrid large sieve -/

/-- **The hybrid large sieve for the family `χθ`.** For `Q, k ≥ 1` and `T ≥ 1`,
`∫_{−T}^{T} ∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} |∑_{n=1}^{N} c_n χ(n) θ(n) n^{it}|² dt
  ≤ 3100 (1 + log T) (Q²kT + N) ∑ |c_n|²`. -/
theorem hybridLargeSieve (hQ : 1 ≤ Q) (hk : 1 ≤ k) (N : ℕ) (c : ℕ → ℂ) {T : ℝ} (hT : 1 ≤ T) :
    famSum Q k (fun q χ θ ↦ ∫ t in -T..T,
        ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
      3100 * (1 + Real.log T) * ((Q : ℝ) ^ 2 * k * T + N) * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by
  set L : ℝ := 7 + 2 * Real.log T with hL
  set T' : ℝ := 2 * T + L with hT'
  set h : ℝ := L / T' with hh
  set X : ℝ := (Q : ℝ) ^ 2 * k with hX
  set S : ℝ := ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 with hS
  have hlog : 0 ≤ Real.log T := Real.log_nonneg hT
  have hlogT : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < T); linarith
  have hL7 : 7 ≤ L := by linarith
  have hT'0 : 0 < T' := by linarith
  have hh0 : 0 ≤ h := by positivity
  have hhT : h * T' = L := by rw [hh]; field_simp
  have hh1 : h ≤ 1 := by rw [hh, div_le_one hT'0]; linarith
  have hT'L : T' ≤ 3 * L * T := by
    nlinarith only [hT', mul_nonneg (sub_nonneg.2 hT) (by linarith : (0 : ℝ) ≤ 3 * L - 2), hL7]
  have hX1 : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [hX]; nlinarith
  have hS0 : 0 ≤ S := by positivity
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- the far terms: `T' e^{−a h²} ≤ 1`
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hexp1 : Real.exp (-(T' ^ 2 / (2 * Real.pi)) * h ^ 2) ≤ Real.exp (-L) := by
    apply Real.exp_le_exp.2
    have e : T' ^ 2 / (2 * Real.pi) * h ^ 2 = L ^ 2 / (2 * Real.pi) := by
      rw [← hhT]; field_simp
    rw [neg_mul, e, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (by linarith : 2 * Real.pi ≤ L) (by linarith : (0 : ℝ) ≤ L)]
  have hexp2 : T' * Real.exp (-L) ≤ 1 := by
    have e7 : (32 : ℝ) ≤ Real.exp 7 := by
      have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7); norm_num at this; linarith
    have eL : Real.exp L = Real.exp 7 * T ^ 2 := by
      rw [hL, Real.exp_add, show 2 * Real.log T = Real.log (T ^ 2) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _), eL]
    have hTT : T ≤ T ^ 2 := by nlinarith only [hT]
    have h32 := mul_le_mul_of_nonneg_right e7 (sq_nonneg T)
    linarith
  have hfar : T' * Real.exp (-(T' ^ 2 / (2 * Real.pi)) * h ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hexp1 hT'0.le).trans hexp2
  -- the near terms: `e^{2h} − 1 ≤ 15 h`
  have hE : Real.exp (2 * h) - 1 ≤ 15 * h := by
    have h1 : Real.exp (2 * h) - 1 ≤ 2 * h * Real.exp (2 * h) := by
      have := Real.add_one_le_exp (-(2 * h))
      have h3 : Real.exp (-(2 * h)) * Real.exp (2 * h) = 1 := by
        rw [← Real.exp_add]; simp
      have h6 := mul_le_mul_of_nonneg_right this (Real.exp_pos (2 * h)).le
      rw [h3] at h6
      linarith
    have h2 : Real.exp (2 * h) ≤ 7.5 := by
      have h4 : Real.exp (2 * h) ≤ Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
      have := Real.exp_one_lt_d9
      have h5 : Real.exp 1 ^ 2 ≤ 7.5 := by nlinarith only [this, Real.exp_pos 1]
      linarith
    nlinarith only [h1, mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * h)]
  have hE0 : 0 ≤ Real.exp (2 * h) - 1 := by
    have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * h); linarith
  have hsq2 : Real.sqrt 2 ≤ 1.5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  refine (hybrid_aux hQ hk N c (by linarith) (by linarith) hT'0 hh0).trans ?_
  set ε : ℝ := Real.exp (-(T' ^ 2 / (2 * Real.pi)) * h ^ 2) with hε
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  -- the three pieces
  have P1 : 3 * T' * (2 * (4 * (N * (Real.exp (2 * h) - 1)))) ≤ 360 * N * L := by
    have : T' * (Real.exp (2 * h) - 1) ≤ 15 * L := by
      rw [← hhT]; nlinarith only [mul_le_mul_of_nonneg_left hE hT'0.le]
    nlinarith only [mul_le_mul_of_nonneg_left this hN0]
  have P2 : 3 * T' * (2 * (4 + 5 * X + 4)) ≤ 234 * L * X * T := by
    have h1 : 5 * X + 8 ≤ 13 * X := by linarith
    have h2 := mul_le_mul hT'L h1 (by linarith) (by positivity)
    nlinarith only [h2]
  have P3 : 3 * T' * (Real.sqrt 2 * (2 * (4 * N + 5 * X + 4)) * ε) ≤ 81 * (N + X * T) := by
    have h1 : 3 * T' * (Real.sqrt 2 * (2 * (4 * N + 5 * X + 4)) * ε) =
        6 * Real.sqrt 2 * (4 * N + 5 * X + 4) * (T' * ε) := by ring
    have h2 : 0 ≤ 6 * Real.sqrt 2 * (4 * N + 5 * X + 4) := by positivity
    rw [h1]
    calc 6 * Real.sqrt 2 * (4 * N + 5 * X + 4) * (T' * ε)
        ≤ 6 * Real.sqrt 2 * (4 * N + 5 * X + 4) * 1 := mul_le_mul_of_nonneg_left hfar h2
      _ ≤ 6 * 1.5 * (4 * N + 5 * X + 4) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 81 * (N + X * T) := by
          have : X ≤ X * T := le_mul_of_one_le_right (by linarith) hT
          linarith
  have hL' : L ≤ 7 * (1 + Real.log T) := by linarith
  have htot : 3 * T' * (2 * (4 * (N * (Real.exp (2 * h) - 1) + 1) + 5 * X + 4) +
      Real.sqrt 2 * (2 * (4 * N + 5 * X + 4)) * ε) ≤ 3100 * (1 + Real.log T) * (X * T + N) := by
    have e : 3 * T' * (2 * (4 * (N * (Real.exp (2 * h) - 1) + 1) + 5 * X + 4) +
        Real.sqrt 2 * (2 * (4 * N + 5 * X + 4)) * ε) =
        3 * T' * (2 * (4 * (N * (Real.exp (2 * h) - 1)))) + 3 * T' * (2 * (4 + 5 * X + 4)) +
          3 * T' * (Real.sqrt 2 * (2 * (4 * N + 5 * X + 4)) * ε) := by ring
    rw [e]
    have hXT : 0 ≤ X * T := by positivity
    have h441 : 360 * N * L + 234 * L * X * T + 81 * (N + X * T) ≤ 441 * L * (X * T + N) := by
      have hLN : (N : ℝ) ≤ L * N := le_mul_of_one_le_left hN0 (by linarith)
      have hLXT : X * T ≤ L * (X * T) := le_mul_of_one_le_left hXT (by linarith)
      have key : 360 * N * L + 234 * L * X * T + 81 * (N + X * T) +
          (81 * (L * N - N) + 81 * (L * (X * T) - X * T) + 126 * (L * (X * T))) =
          441 * L * (X * T + N) := by ring
      have k2 : 0 ≤ 81 * (L * N - N) + 81 * (L * (X * T) - X * T) + 126 * (L * (X * T)) := by
        have := mul_nonneg (by linarith : (0 : ℝ) ≤ L) hXT
        linarith
      linarith
    calc _ ≤ 360 * N * L + 234 * L * X * T + 81 * (N + X * T) := by linarith
      _ ≤ 441 * L * (X * T + N) := h441
      _ ≤ 441 * (7 * (1 + Real.log T)) * (X * T + N) := by gcongr
      _ ≤ 3100 * (1 + Real.log T) * (X * T + N) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hlog]) (by positivity)
  calc _ ≤ 3100 * (1 + Real.log T) * (X * T + N) * S := mul_le_mul_of_nonneg_right htot hS0
    _ = _ := by rw [hX, hS]

end Young.Hybrid
