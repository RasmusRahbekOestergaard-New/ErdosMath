import ElliottHalberstam.ThetaForm

/-!
# The `ϑ` form and the `π` form: partial summation

Discrete Abel summation relates `π(N; q, a) − π(N)/φ(q)` to the values
`ϑ(n; q, a) − ϑ(n)/φ(q)`, `n ≤ N`, and conversely:

* `E_le_ETheta`: `E(N; q) ≤ E_ϑ(N; q)/log N + ∑_{2 ≤ n < N} (1/log n − 1/log(n+1)) E_ϑ(n; q)`;
* `ETheta_le_E`: `E_ϑ(N; q) ≤ E(N; q) log N + ∑_{2 ≤ n < N} (log(n+1) − log n) E(n; q)`.
-/

open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-! ### Discrete Abel summation -/

theorem sum_Ioc_zero_succ (g : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Ioc 0 (N + 1), g m = ∑ m ∈ Ioc 0 N, g m + g (N + 1) := by
  have : Ioc 0 (N + 1) = insert (N + 1) (Ioc 0 N) := by ext m; simp; omega
  rw [this, sum_insert (by simp), add_comm]

theorem sum_Ico_two_sub (g : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ Ico 2 N, (g n - g (n + 1)) = g 2 - g N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih => rw [sum_Ico_succ_top hN, ih]; ring

/-- Abel summation, from the `log`-weighted sums to the counts. -/
theorem abel_count (f : ℕ → ℝ) (hf : f 1 = 0) {N : ℕ} (hN : 2 ≤ N) :
    ∑ m ∈ Ioc 0 N, f m = (∑ m ∈ Ioc 0 N, f m * Real.log m) / Real.log N +
      ∑ n ∈ Ico 2 N, (∑ m ∈ Ioc 0 n, f m * Real.log m) *
        (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have : Ioc 0 2 = {1, 2} := by decide
    rw [this]
    simp [hf, h2]
  | succ N hN ih =>
    have h1 : Real.log N ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
    have h2 : Real.log ((N + 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < N + 1))).ne'
    rw [sum_Ioc_zero_succ, sum_Ico_succ_top hN, ih, sum_Ioc_zero_succ]
    field_simp
    ring

/-- Abel summation, from the counts to the `log`-weighted sums. -/
theorem abel_log (f : ℕ → ℝ) (hf : f 1 = 0) {N : ℕ} (hN : 2 ≤ N) :
    ∑ m ∈ Ioc 0 N, f m * Real.log m = (∑ m ∈ Ioc 0 N, f m) * Real.log N -
      ∑ n ∈ Ico 2 N, (∑ m ∈ Ioc 0 n, f m) *
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have : Ioc 0 2 = {1, 2} := by decide
    rw [this]
    simp [hf]
  | succ N hN ih =>
    rw [sum_Ioc_zero_succ, sum_Ico_succ_top hN, ih, sum_Ioc_zero_succ]
    ring

/-! ### The error terms as sums over `m ≤ N` -/

theorem primeCountingMod_eq (N q : ℕ) (a : ZMod q) :
    primeCountingMod N q a = #{m ∈ Ioc 0 N | ((m : ℕ) : ZMod q) = a ∧ m.Prime} := by
  rw [primeCountingMod]
  congr 1
  ext m
  simp only [mem_filter, Nat.mem_primesLE, mem_Ioc]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h2.pos, h1⟩, h3, h2⟩, fun ⟨⟨_, h1⟩, h3, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

theorem primeCounting_eq (N : ℕ) : Nat.primeCounting N = #{m ∈ Ioc 0 N | m.Prime} := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext m
  simp only [mem_filter, Nat.mem_primesLE, mem_Ioc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h2.pos, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- The indicator combination whose partial sums are `π(N; q, a) − π(N)/φ(q)`. -/
noncomputable def fErr (q : ℕ) (a : ZMod q) (m : ℕ) : ℝ :=
  (if ((m : ℕ) : ZMod q) = a ∧ m.Prime then 1 else 0) -
    (if m.Prime then 1 else 0) / (q.totient : ℝ)

theorem fErr_one (q : ℕ) (a : ZMod q) : fErr q a 1 = 0 := by
  simp [fErr, Nat.not_prime_one]

theorem sum_fErr (N q : ℕ) (a : ZMod q) :
    ∑ m ∈ Ioc 0 N, fErr q a m =
      (primeCountingMod N q a : ℝ) - (Nat.primeCounting N : ℝ) / (q.totient : ℝ) := by
  simp only [fErr, sum_sub_distrib, ← sum_div, sum_boole]
  rw [primeCountingMod_eq, primeCounting_eq]

theorem sum_fErr_mul_log (N q : ℕ) (a : ZMod q) :
    ∑ m ∈ Ioc 0 N, fErr q a m * Real.log m =
      thetaMod N q a - Chebyshev.theta N / (q.totient : ℝ) := by
  simp only [fErr, sub_mul, div_mul_eq_mul_div, sum_sub_distrib, ← sum_div, ite_mul, one_mul,
    zero_mul, ← sum_filter]
  rw [thetaMod, Chebyshev.theta, Nat.floor_natCast]

/-! ### The two inequalities -/

theorem abs_thetaMod_sub_le {N q : ℕ} (hq : 1 ≤ q) (u : (ZMod q)ˣ) :
    |thetaMod N q u - Chebyshev.theta N / (q.totient : ℝ)| ≤ ETheta N q := by
  have : NeZero q := ⟨by omega⟩
  exact le_ciSup (f := fun a : (ZMod q)ˣ ↦
    |thetaMod N q a - Chebyshev.theta N / (q.totient : ℝ)|) (Set.finite_range _).bddAbove u

theorem abs_primeCountingMod_sub_le {N q : ℕ} (hq : 1 ≤ q) (u : (ZMod q)ˣ) :
    |(primeCountingMod N q u : ℝ) - (Nat.primeCounting N : ℝ) / (q.totient : ℝ)| ≤ E N q := by
  have : NeZero q := ⟨by omega⟩
  exact le_ciSup (f := fun a : (ZMod q)ˣ ↦
    |(primeCountingMod N q a : ℝ) - (Nat.primeCounting N : ℝ) / (q.totient : ℝ)|)
    (Set.finite_range _).bddAbove u

theorem log_natCast_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log n :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < n))

theorem invLog_weight_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ 1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
  have h1 := log_natCast_pos hn
  have h2 : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by push_cast; linarith)
  rw [sub_nonneg]
  exact one_div_le_one_div_of_le h1 h2

theorem log_weight_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n := by
  rw [sub_nonneg]
  exact Real.log_le_log (by positivity) (by push_cast; linarith)

/-- `E(N; q) ≤ E_ϑ(N; q)/log N + ∑_{2 ≤ n < N} (1/log n − 1/log(n+1)) E_ϑ(n; q)`. -/
theorem E_le_ETheta {N q : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q) :
    E N q ≤ 1 / Real.log N * ETheta N q +
      ∑ n ∈ Ico 2 N, (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ)) * ETheta n q := by
  have : NeZero q := ⟨by omega⟩
  refine ciSup_le fun u ↦ ?_
  rw [← sum_fErr, abel_count _ (fErr_one q u) hN]
  have hlogN := log_natCast_pos hN
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [sum_fErr_mul_log, abs_div, abs_of_pos hlogN, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_thetaMod_sub_le hq u) (by positivity)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn ↦ ?_)
    rw [mem_Ico] at hn
    rw [sum_fErr_mul_log, abs_mul, abs_of_nonneg (invLog_weight_nonneg hn.1), mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_thetaMod_sub_le hq u) (invLog_weight_nonneg hn.1)

/-- `E_ϑ(N; q) ≤ E(N; q) log N + ∑_{2 ≤ n < N} (log(n+1) − log n) E(n; q)`. -/
theorem ETheta_le_E {N q : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q) :
    ETheta N q ≤ Real.log N * E N q +
      ∑ n ∈ Ico 2 N, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) * E n q := by
  have : NeZero q := ⟨by omega⟩
  refine ciSup_le fun u ↦ ?_
  rw [← sum_fErr_mul_log, abel_log _ (fErr_one q u) hN]
  have hlogN := log_natCast_pos hN
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [sum_fErr, abs_mul, abs_of_pos hlogN, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_primeCountingMod_sub_le hq u) hlogN.le
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn ↦ ?_)
    rw [mem_Ico] at hn
    rw [sum_fErr, abs_mul, abs_of_nonneg (log_weight_nonneg hn.1), mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_primeCountingMod_sub_le hq u) (log_weight_nonneg hn.1)

end ElliottHalberstam
