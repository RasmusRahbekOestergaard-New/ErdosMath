/-
The three-primes theorem, assuming the prime number theorem with a log-power error term.
-/
import ThreePrimes.Assembly
import ThreePrimes.PsiBounds
import ThreePrimes.Reduction

/-!
# Three primes from the prime number theorem with error term

We fix the parameters of the circle method as functions of `N`: with `λ = 1 + log 2N`,

* the major arcs have level `P = ⌊λ¹²⌋` and width `L/N` with `L = P³`;
* Vaughan's identity is used with `U = V = P²`;
* the roots of unity have order `M = 2N + 1`.

On the minor arcs (`norm_S_minor_le`), Vinogradov's bound gives `|S| ≤ 173 λ³ N/√P`; on the
major arcs (`exists_norm_S_sub_major_le`, from `PNTStatement` with `A = 80`) the error is
`δ = P(CN/(log N)⁸⁰)(1 + 2πL) + P log N`.  Feeding both into `M_R_ge`, with
`K₃(N) ≥ N²/16` and `Re 𝔖_P(N) ≥ 1/2`, gives `R(N) ≥ N²/64` for large odd `N`
(`R_lower_of_PNT`), and so `threePrimes_of_PNT`.
-/

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical

namespace ThreePrimes

/-- Bound for the type I quantity of `norm_S_le`. -/
theorem TI_le {q N U : ℕ} {p : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : 1 ≤ q) (hqN : q ≤ N)
    (hU : 1 ≤ U) (hUN : U ≤ N) :
    TI q N U ≤ (1 + Real.log (2 * N)) * (16 * U + 8 * q + 8 * N / p) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlq : Real.log (2 * q) ≤ Real.log (2 * N) :=
    Real.log_le_log (by positivity) (by have : (q : ℝ) ≤ N := by exact_mod_cast hqN
                                        linarith)
  have hlq0 : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith)
  have hlU : Real.log U ≤ Real.log (2 * N) := Real.log_le_log (by exact_mod_cast hU) (by
    have : (U : ℝ) ≤ N := by exact_mod_cast hUN
    have : (0 : ℝ) ≤ N := by positivity
    linarith)
  have hlU0 : 0 ≤ Real.log U := Real.log_natCast_nonneg U
  have hNq : (N : ℝ) / q ≤ N / p := div_le_div_of_nonneg_left (by positivity) hp hpq
  unfold TI
  have e1 : (4 * (U : ℝ) / q + 1) * (4 * q * (1 + Real.log (2 * q))) =
      (16 * U + 4 * q) * (1 + Real.log (2 * q)) := by field_simp; ring
  rw [e1]
  have h1 : (16 * (U : ℝ) + 4 * q) * (1 + Real.log (2 * q)) ≤
      (16 * U + 4 * q) * (1 + Real.log (2 * N)) := by gcongr
  have h2 : 8 * (N : ℝ) / q * (1 + Real.log U) ≤ 8 * (N / p) * (1 + Real.log (2 * N)) := by
    rw [mul_div_assoc]; gcongr
  have h3 : (4 : ℝ) * q ≤ 4 * q * (1 + Real.log (2 * N)) := by
    have : 0 ≤ Real.log (2 * N) := hlq0.trans hlq
    nlinarith
  rw [show (8 : ℝ) * N / p = 8 * (N / p) by ring]
  linarith

theorem TI_nonneg {q N U : ℕ} (hq : 1 ≤ q) (hU : 1 ≤ U) : 0 ≤ TI q N U := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log U := Real.log_natCast_nonneg U
  unfold TI
  positivity

theorem WII_nonneg {q N U V : ℕ} (hq : 1 ≤ q) : 0 ≤ WII q N U V := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by linarith)
  unfold WII
  positivity

/-- Bound for the type II quantity of `norm_S_le`. -/
theorem WII_le {q N U V : ℕ} {p : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : 1 ≤ q) (hqN : q ≤ N)
    (hU : 1 ≤ U) (hV : 1 ≤ V) :
    WII q N U V ≤ (1 + Real.log (2 * N)) * (8 * N / p + 16 * N / U + 2 * N / V + 4 * q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV
  have hlq : Real.log (2 * q) ≤ Real.log (2 * N) :=
    Real.log_le_log (by positivity) (by have : (q : ℝ) ≤ N := by exact_mod_cast hqN
                                        linarith)
  have hlq0 : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith)
  have hl0 : 0 ≤ Real.log (2 * N) := hlq0.trans hlq
  have hNq : (N : ℝ) / q ≤ N / p := div_le_div_of_nonneg_left (by positivity) hp hpq
  unfold WII
  have h1 : 8 * (N : ℝ) / q ≤ (1 + Real.log (2 * N)) * (8 * N / p) := by
    rw [mul_div_assoc, mul_div_assoc]
    nlinarith [div_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hp.le]
  have h2 : 16 * (N : ℝ) * (1 + Real.log (2 * q)) / U ≤ (1 + Real.log (2 * N)) * (16 * N / U) := by
    rw [mul_div_assoc', mul_comm]
    gcongr
  have h3 : 2 * (N : ℝ) / V ≤ (1 + Real.log (2 * N)) * (2 * N / V) := by
    have : 0 ≤ 2 * (N : ℝ) / V := by positivity
    nlinarith
  have h4 : 4 * (q : ℝ) * (1 + Real.log (2 * q)) ≤ (1 + Real.log (2 * N)) * (4 * q) := by
    rw [mul_comm]; gcongr
  nlinarith

/-- **Minor arcs**: `|S(N, j/M)| ≤ 173 λ³ N / √P` with `λ = 1 + log 2N`. -/
theorem norm_S_minor_le {M N P j : ℕ} (hP : 2 ≤ P) (hPN : 2 * P ^ 5 < N)
    (hj : j ∈ minor M N (P ^ 3) P) :
    ‖S N (j / M)‖ ≤ 173 * (1 + Real.log (2 * N)) ^ 3 * N / Real.sqrt P := by
  have hP1 : 1 ≤ P ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hP3N : P ^ 3 ≤ N := by
    have : P ^ 3 ≤ P ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  obtain ⟨a, q, hPq, hqL, hcop, happrox⟩ := minor_approx hj hP1 hP3N
  have hq2 : 2 ≤ q := by omega
  have hqN : q ≤ N := le_trans (Nat.le_mul_of_pos_right q (by positivity)) hqL
  have hN1 : 1 ≤ N := by omega
  have hU : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hUV : P ^ 2 * P ^ 2 ≤ N := by
    have : P ^ 2 * P ^ 2 ≤ P ^ 5 := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hS := norm_S_le hq2 hcop happrox hN1 hU hU hUV
  -- real parameters
  have hp2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hn0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hpq : (P : ℝ) ≤ q := by exact_mod_cast hPq.le
  have hqn : (q : ℝ) * (P : ℝ) ^ 3 ≤ N := by exact_mod_cast hqL
  have hp5 : 2 * (P : ℝ) ^ 5 < N := by exact_mod_cast hPN
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hlogN : Real.log (N : ℝ) ≤ Real.log (2 * N) := Real.log_le_log hn0 (by linarith)
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * N) :=
    Real.log_le_log (by positivity) (by linarith)
  have hnatlog := natLog_two_le N
  set lam := 1 + Real.log (2 * N) with hlam
  set p : ℝ := (P : ℝ) with hpdef
  set n : ℝ := (N : ℝ) with hndef
  have hp0 : 0 < p := by linarith
  have hlam1 : 1 ≤ lam := by linarith
  have hlogN' : Real.log n ≤ lam := by linarith
  have hlogN1' : Real.log (n + 1) ≤ lam := by linarith
  have hnatlog' : (Nat.log 2 N : ℝ) + 1 ≤ 2 * lam := by linarith
  have hp1 : (1 : ℝ) ≤ p := by linarith
  -- `q ≤ n/p³ ≤ n/p`, `p² ≤ n/p³`, `p⁴ ≤ n/p`
  have hq_le : (q : ℝ) ≤ n / p := by
    rw [le_div_iff₀ hp0]
    have : (q : ℝ) * p ≤ q * p ^ 3 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hp1 (by norm_num)) (by positivity)
    linarith
  have hp4 : p ^ 4 ≤ n / p := by
    rw [le_div_iff₀ hp0, show p ^ 4 * p = p ^ 5 by ring]
    have : 0 ≤ p ^ 5 := by positivity
    linarith
  have hp2' : p ^ 2 ≤ n / p := (pow_le_pow_right₀ hp1 (by norm_num)).trans hp4
  have hnp : 0 ≤ n / p := by positivity
  -- type I and type II quantities
  have hTI1 : TI q N (P ^ 2) ≤ lam * (32 * (n / p)) := by
    have h := TI_le (p := p) hp0 hpq (by omega) hqN hU (by nlinarith)
    have : (16 * ((P ^ 2 : ℕ) : ℝ) + 8 * q + 8 * N / p) ≤ 32 * (n / p) := by
      push_cast
      rw [mul_div_assoc]
      linarith
    exact h.trans (mul_le_mul_of_nonneg_left this (by linarith))
  have hTI2 : TI q N (P ^ 2 * P ^ 2) ≤ lam * (32 * (n / p)) := by
    have h := TI_le (p := p) hp0 hpq (by omega) hqN (Nat.one_le_iff_ne_zero.2 (by positivity))
      hUV
    have : (16 * ((P ^ 2 * P ^ 2 : ℕ) : ℝ) + 8 * q + 8 * N / p) ≤ 32 * (n / p) := by
      push_cast
      rw [mul_div_assoc, ← pow_add]
      norm_num
      linarith
    exact h.trans (mul_le_mul_of_nonneg_left this (by linarith))
  have hWII : WII q N (P ^ 2) (P ^ 2) ≤ lam * (30 * (n / p)) := by
    have h := WII_le (p := p) hp0 hpq (by omega) hqN hU hU
    have hdiv : n / ((P ^ 2 : ℕ) : ℝ) ≤ n / p := by
      push_cast
      exact div_le_div_of_nonneg_left hn0.le hp0 (by nlinarith)
    have : (8 * (N : ℝ) / p + 16 * N / ((P ^ 2 : ℕ) : ℝ) + 2 * N / ((P ^ 2 : ℕ) : ℝ) + 4 * q) ≤
        30 * (n / p) := by
      rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]
      linarith
    exact h.trans (mul_le_mul_of_nonneg_left this (by linarith))
  -- the square root
  have hsqrt : Real.sqrt (n * WII q N (P ^ 2) (P ^ 2)) ≤ n * (6 * lam / Real.sqrt p) := by
    have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
    have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
    rw [Real.sqrt_le_left (by positivity)]
    calc n * WII q N (P ^ 2) (P ^ 2) ≤ n * (lam * (30 * (n / p))) :=
          mul_le_mul_of_nonneg_left hWII hn0.le
      _ = 30 * lam * n ^ 2 / p := by ring
      _ ≤ 36 * lam ^ 2 * n ^ 2 / p := by
          have h := le_self_pow₀ hlam1 (show 2 ≠ 0 by norm_num)
          have : 30 * lam * n ^ 2 ≤ 36 * lam ^ 2 * n ^ 2 := by nlinarith [sq_nonneg n]
          exact div_le_div_of_nonneg_right this hp0.le
      _ = (n * (6 * lam / Real.sqrt p)) ^ 2 := by rw [mul_pow, div_pow, hsq]; ring
  -- assemble
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  have hsqp : Real.sqrt p ≤ p := by
    rw [Real.sqrt_le_left hp0.le]
    exact le_self_pow₀ hp1 (by norm_num)
  have hfinal : ‖S N (j / M)‖ ≤ lam ^ 2 * (161 * (n / p)) + 12 * lam ^ 3 * n / Real.sqrt p := by
    refine hS.trans ?_
    have hV : ((P ^ 2 : ℕ) : ℝ) * Real.log N ≤ lam * (n / p) := by
      push_cast
      exact mul_le_mul hp2' hlogN' hlog0 hnp |>.trans_eq (by ring)
    have hT1 : 4 * Real.log (N + 1) * TI q N (P ^ 2) ≤ 4 * lam * (lam * (32 * (n / p))) := by
      have : 0 ≤ TI q N (P ^ 2) := TI_nonneg (by omega) hU
      have hl1 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
      gcongr
    have hT2 : Real.log (N + 1) * TI q N (P ^ 2 * P ^ 2) ≤ lam * (lam * (32 * (n / p))) := by
      have : 0 ≤ TI q N (P ^ 2 * P ^ 2) :=
        TI_nonneg (by omega) (Nat.one_le_iff_ne_zero.2 (by positivity))
      have hl1 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
      gcongr
    have hT3 : ((Nat.log 2 N : ℝ) + 1) * (Real.log N * √(N * WII q N (P ^ 2) (P ^ 2))) ≤
        2 * lam * (lam * (n * (6 * lam / Real.sqrt p))) := by
      gcongr
    have e3 : 2 * lam * (lam * (n * (6 * lam / Real.sqrt p))) =
        12 * lam ^ 3 * n / Real.sqrt p := by ring
    have hlam2 : lam * (n / p) ≤ lam ^ 2 * (n / p) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hlam1 (by norm_num)) hnp
    have e1 : 4 * lam * (lam * (32 * (n / p))) = 128 * (lam ^ 2 * (n / p)) := by ring
    have e2 : lam * (lam * (32 * (n / p))) = 32 * (lam ^ 2 * (n / p)) := by ring
    have e4 : lam ^ 2 * (161 * (n / p)) = 161 * (lam ^ 2 * (n / p)) := by ring
    rw [e4]
    linarith
  refine hfinal.trans ?_
  have h1 : lam ^ 2 * (161 * (n / p)) ≤ 161 * lam ^ 3 * n / Real.sqrt p := by
    have : n / p ≤ n / Real.sqrt p := div_le_div_of_nonneg_left hn0.le hsp hsqp
    have : lam ^ 2 ≤ lam ^ 3 := pow_le_pow_right₀ hlam1 (by norm_num)
    calc lam ^ 2 * (161 * (n / p)) ≤ lam ^ 3 * (161 * (n / Real.sqrt p)) := by gcongr
      _ = 161 * lam ^ 3 * n / Real.sqrt p := by ring
  have h2 : 161 * lam ^ 3 * n / Real.sqrt p + 12 * lam ^ 3 * n / Real.sqrt p =
      173 * lam ^ 3 * n / Real.sqrt p := by ring
  linarith

end ThreePrimes

namespace ThreePrimes

theorem Λ2_le (N : ℕ) : Λ2 N ≤ N * Real.log N ^ 2 := by
  unfold Λ2
  calc ∑ n ∈ Icc 1 N, Λ n ^ 2 ≤ ∑ n ∈ Icc 1 N, Real.log N ^ 2 :=
        sum_le_sum fun n hn ↦ pow_le_pow_left₀ vonMangoldt_nonneg
          (vonMangoldt_le_log_of_le (mem_Icc.1 hn).2) 2
    _ = N * Real.log N ^ 2 := by simp

theorem Λ2_nonneg (N : ℕ) : 0 ≤ Λ2 N := sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Major arcs**, in the form needed by `M_R_ge`. -/
theorem norm_major_le {C A : ℝ} {N M L P : ℕ} (hN : 1 ≤ N)
    (hmaj : ∀ q : ℕ, 1 ≤ q → ∀ a : ℤ, IsCoprime a q → ∀ β : ℝ,
      ‖S N (a / q + β) - (((μ q : ℤ) : ℂ) / q.totient) * T N β‖ ≤
        q.totient * (C * N / Real.log N ^ A * (1 + 2 * Real.pi * |β| * N)) + q * Real.log N)
    (hC : 0 ≤ C) {x : Σ _ : ℕ, ℕ} (hx : x ∈ arcIdx P) {j : ℕ} (hj : j ∈ arc M N L x) :
    ‖S N (j / M) - cq x.1 * T N (j / M - x.2 / x.1)‖ ≤
      P * (C * N / Real.log N ^ A * (1 + 2 * Real.pi * L)) + P * Real.log N := by
  obtain ⟨hq1, hqP, -, hcop⟩ := mem_arcIdx.1 hx
  set y := (j : ℝ) / M - (x.2 : ℝ) / x.1 with hy
  set β := y - round y with hβ
  have hdist : |β| ≤ L / N := (mem_filter.1 hj).2
  have hS : S N (j / M) = S N (((x.2 : ℤ) : ℝ) / x.1 + β) := by
    have e : (j : ℝ) / M = (((x.2 : ℤ) : ℝ) / x.1 + β) + ((round y : ℤ) : ℝ) := by
      simp only [hβ, hy]; push_cast; ring
    rw [e, S_add_int]
  have hT : T N y = T N β := by
    have e : y = β + ((round y : ℤ) : ℝ) := by simp only [hβ]; ring
    rw [e, T_add_int]
  have h := hmaj x.1 hq1 x.2 (Nat.isCoprime_iff_coprime.2 hcop) β
  rw [hS, hT]
  refine h.trans ?_
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hE : 0 ≤ C * N / Real.log N ^ A := by
    have : 0 ≤ Real.log N ^ A := Real.rpow_nonneg hlog A
    positivity
  have hφ : (x.1.totient : ℝ) ≤ P := by
    exact_mod_cast (Nat.totient_le x.1).trans hqP
  have hqP' : (x.1 : ℝ) ≤ P := by exact_mod_cast hqP
  have hβN : |β| * N ≤ L := by
    rw [le_div_iff₀ hNr] at hdist; exact hdist
  have h1 : 1 + 2 * Real.pi * |β| * N ≤ 1 + 2 * Real.pi * L := by
    have := Real.pi_pos
    nlinarith
  have h2 : 0 ≤ 1 + 2 * Real.pi * |β| * N := by
    have := Real.pi_pos
    positivity
  calc (x.1.totient : ℝ) * (C * N / Real.log N ^ A * (1 + 2 * Real.pi * |β| * N)) +
        x.1 * Real.log N
      ≤ P * (C * N / Real.log N ^ A * (1 + 2 * Real.pi * L)) + P * Real.log N := by
        gcongr

end ThreePrimes

namespace ThreePrimes

/-- `⌊N/3⌋ ≥ N/4` for `N ≥ 8`, so `K₃(N) ≥ N²/16`. -/
theorem K3_ge_sq (N : ℕ) (hN : 8 ≤ N) : (N : ℝ) ^ 2 / 16 ≤ K3 N := by
  refine le_trans ?_ (K3_ge N)
  have h : (N : ℝ) / 4 ≤ ((N / 3 : ℕ) : ℝ) := by
    have h3 : N ≤ 3 * (N / 3) + 2 := by omega
    have h3' : (N : ℝ) ≤ 3 * ((N / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h3
    have : (8 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h0 : 0 ≤ (N : ℝ) / 4 := by positivity
  calc (N : ℝ) ^ 2 / 16 = ((N : ℝ) / 4) ^ 2 := by ring
    _ ≤ ((N / 3 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ h0 h 2

/-- Error term 1 (minor arcs) is at most `M N²/192`. -/
theorem err_minor_le {lam n m P Q2 : ℝ} (hlam : 100000 ≤ lam) (hP : lam ^ 12 / 2 ≤ P)
    (hn : 0 < n) (hm : 0 < m) (hQ2 : Q2 ≤ n * lam ^ 2) :
    173 * lam ^ 3 * n / Real.sqrt P * (m * Q2) ≤ m * n ^ 2 / 192 := by
  have hlam0 : 0 < lam := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hsqrtP : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  have hsq : lam ^ 6 / 2 ≤ Real.sqrt P := by
    rw [Real.le_sqrt (by positivity) hP0.le]
    have : (lam ^ 6 / 2) ^ 2 = lam ^ 12 / 4 := by ring
    have : 0 ≤ lam ^ 12 := by positivity
    linarith
  have hS0 : 0 ≤ 173 * lam ^ 3 * n / Real.sqrt P := by positivity
  have h1 : 173 * lam ^ 3 * n / Real.sqrt P * Q2 ≤ 173 * lam ^ 5 * n ^ 2 / Real.sqrt P := by
    calc 173 * lam ^ 3 * n / Real.sqrt P * Q2 ≤ 173 * lam ^ 3 * n / Real.sqrt P * (n * lam ^ 2) :=
          mul_le_mul_of_nonneg_left hQ2 hS0
      _ = 173 * lam ^ 5 * n ^ 2 / Real.sqrt P := by ring
  have h2 : 173 * lam ^ 5 * n ^ 2 / Real.sqrt P ≤ n ^ 2 / 192 := by
    rw [div_le_div_iff₀ hsqrtP (by norm_num)]
    have h5 : 0 < lam ^ 5 := by positivity
    have h6 : 173 * 192 * 2 * lam ^ 5 ≤ lam ^ 6 := by
      rw [pow_succ]
      have : (173 * 192 * 2 : ℝ) ≤ lam := by linarith
      exact mul_le_mul_of_nonneg_right this h5.le |>.trans_eq (by ring)
    have hn2 : 0 ≤ n ^ 2 := sq_nonneg n
    calc 173 * lam ^ 5 * n ^ 2 * 192 = (173 * 192 * 2 * lam ^ 5) * (n ^ 2 / 2) := by ring
      _ ≤ lam ^ 6 * (n ^ 2 / 2) := by gcongr
      _ = n ^ 2 * (lam ^ 6 / 2) := by ring
      _ ≤ n ^ 2 * Real.sqrt P := by gcongr
  calc 173 * lam ^ 3 * n / Real.sqrt P * (m * Q2) =
        m * (173 * lam ^ 3 * n / Real.sqrt P * Q2) := by ring
    _ ≤ m * (n ^ 2 / 192) := mul_le_mul_of_nonneg_left (h1.trans h2) hm.le
    _ = m * n ^ 2 / 192 := by ring

/-- Error term 2 (major arcs) is at most `M N²/192`. -/
theorem err_major_le {lam ℓ n m P C δ Q2 : ℝ} (hlam1 : 1 ≤ lam) (hlam2ℓ : lam ≤ 2 * ℓ)
    (hP0 : 0 < P) (hPle : P ≤ lam ^ 12) (hC : 0 ≤ C) (hK6 : 24 * 384 * C * 2 ^ 80 ≤ lam ^ 6)
    (hpoly : 1152 * lam ^ 60 ≤ n) (hn : 0 < n) (hm : 0 < m) (hQ2 : Q2 ≤ n * lam ^ 2)
    (hδ0 : 0 ≤ δ) (hδle : δ ≤ 8 * (C * n / ℓ ^ 80) * P ^ 4 + P * lam) :
    P ^ 2 * (3 / 2 * δ * (m * Q2 + m * n)) ≤ m * n ^ 2 / 192 := by
  have hlam0 : 0 < lam := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hQ2n : Q2 + n ≤ 2 * n * lam ^ 2 := by
    have : n ≤ n * lam ^ 2 := le_mul_of_one_le_right hn.le (one_le_pow₀ hlam1)
    linarith
  have hEP : 3 * P ^ 2 * lam ^ 2 * (8 * (C * n / ℓ ^ 80) * P ^ 4) ≤ n / 384 := by
    have hP6 : P ^ 6 ≤ lam ^ 72 := by
      calc P ^ 6 ≤ (lam ^ 12) ^ 6 := pow_le_pow_left₀ hP0.le hPle 6
        _ = lam ^ 72 := by rw [← pow_mul]
    have hℓ80 : lam ^ 80 ≤ 2 ^ 80 * ℓ ^ 80 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hlam0.le hlam2ℓ 80
    have hℓ80' : 0 < ℓ ^ 80 := by positivity
    rw [show 3 * P ^ 2 * lam ^ 2 * (8 * (C * n / ℓ ^ 80) * P ^ 4) =
      24 * C * n * (P ^ 6 * lam ^ 2) / ℓ ^ 80 by ring]
    rw [div_le_div_iff₀ hℓ80' (by norm_num)]
    have h1 : 24 * C * n * (P ^ 6 * lam ^ 2) * 384 ≤ 24 * C * n * lam ^ 74 * 384 := by
      have : P ^ 6 * lam ^ 2 ≤ lam ^ 74 := by
        calc P ^ 6 * lam ^ 2 ≤ lam ^ 72 * lam ^ 2 := by gcongr
          _ = lam ^ 74 := by ring
      gcongr
    have h74 : 0 ≤ n * lam ^ 74 := by positivity
    have h2 : 24 * C * n * lam ^ 74 * 384 * 2 ^ 80 ≤ n * lam ^ 80 := by
      calc 24 * C * n * lam ^ 74 * 384 * 2 ^ 80 = (n * lam ^ 74) * (24 * 384 * C * 2 ^ 80) := by
            ring
        _ ≤ (n * lam ^ 74) * lam ^ 6 := mul_le_mul_of_nonneg_left hK6 h74
        _ = n * lam ^ 80 := by ring
    have h3 : n * lam ^ 80 ≤ n * (2 ^ 80 * ℓ ^ 80) := mul_le_mul_of_nonneg_left hℓ80 hn.le
    have h4 : (2 : ℝ) ^ 80 * (24 * C * n * (P ^ 6 * lam ^ 2) * 384) ≤
        2 ^ 80 * (n * ℓ ^ 80) := by
      calc (2 : ℝ) ^ 80 * (24 * C * n * (P ^ 6 * lam ^ 2) * 384)
          ≤ 2 ^ 80 * (24 * C * n * lam ^ 74 * 384) := by gcongr
        _ = 24 * C * n * lam ^ 74 * 384 * 2 ^ 80 := by ring
        _ ≤ n * (2 ^ 80 * ℓ ^ 80) := h2.trans h3
        _ = 2 ^ 80 * (n * ℓ ^ 80) := by ring
    have := le_of_mul_le_mul_left h4 (by positivity)
    linarith
  have hPl : 3 * P ^ 2 * lam ^ 2 * (P * lam) ≤ n / 384 := by
    have hP3 : P ^ 3 ≤ lam ^ 36 := by
      calc P ^ 3 ≤ (lam ^ 12) ^ 3 := pow_le_pow_left₀ hP0.le hPle 3
        _ = lam ^ 36 := by rw [← pow_mul]
    have h39 : lam ^ 39 ≤ lam ^ 60 := pow_le_pow_right₀ hlam1 (by norm_num)
    calc 3 * P ^ 2 * lam ^ 2 * (P * lam) = 3 * (P ^ 3 * lam ^ 3) := by ring
      _ ≤ 3 * (lam ^ 36 * lam ^ 3) := by gcongr
      _ = 3 * lam ^ 39 := by ring
      _ ≤ n / 384 := by linarith
  have hδ3 : 3 * P ^ 2 * lam ^ 2 * δ ≤ n / 192 := by
    have : 3 * P ^ 2 * lam ^ 2 * δ ≤ 3 * P ^ 2 * lam ^ 2 * (8 * (C * n / ℓ ^ 80) * P ^ 4 + P * lam) :=
      mul_le_mul_of_nonneg_left hδle (by positivity)
    linarith
  calc P ^ 2 * (3 / 2 * δ * (m * Q2 + m * n))
      = 3 / 2 * P ^ 2 * δ * m * (Q2 + n) := by ring
    _ ≤ 3 / 2 * P ^ 2 * δ * m * (2 * n * lam ^ 2) := by gcongr
    _ = m * n * (3 * P ^ 2 * lam ^ 2 * δ) := by ring
    _ ≤ m * n * (n / 192) := by gcongr
    _ = m * n ^ 2 / 192 := by ring

/-- Error term 3 (tails of the model sums) is at most `M N²/192`. -/
theorem err_tail_le {P n m : ℝ} (hP : 96 ≤ P) (hn : 0 < n) (hm : 0 < m) :
    P ^ 2 * (n / (2 * P ^ 3) * (m * n)) ≤ m * n ^ 2 / 192 := by
  have hP0 : 0 < P := by linarith
  rw [show P ^ 2 * (n / (2 * P ^ 3) * (m * n)) = m * n ^ 2 / (2 * P) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : 0 ≤ m * n ^ 2 := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The lower bound** `R(N) ≥ N²/64` for large odd `N`, assuming the prime number theorem
with error term. -/
theorem R_lower_of_PNT (hPNT : PNTStatement) :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, Odd N → c * (N : ℝ) ^ 2 ≤ R N := by
  obtain ⟨C, hC, N₁, hmajC⟩ := exists_norm_S_sub_major_le hPNT (A := 80) (by norm_num)
  set K : ℝ := 24 * 384 * C * 2 ^ 80 with hK
  set B : ℝ := 100000 + K with hB
  have hK0 : 0 < K := by positivity
  have ev1 : ∀ᶠ N : ℕ in atTop, B ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B
  have ev2 : ∀ᶠ N : ℕ in atTop, 1152 * 2 ^ 60 * Real.log N ^ 60 ≤ N := by
    have ho := isLittleO_log_rpow_rpow_atTop (r := (60 : ℝ)) (s := 1) (by norm_num)
    have hb := ho.def (c := 1 / (1152 * 2 ^ 60)) (by positivity)
    have hb' := tendsto_natCast_atTop_atTop.eventually hb
    filter_upwards [hb', eventually_ge_atTop 1] with N hN hN1
    have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hlog : 0 ≤ Real.log N := Real.log_nonneg hN0
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.rpow_one, show Real.log N ^ (60 : ℝ) = Real.log N ^ (60 : ℕ) by
        rw [← Real.rpow_natCast]; norm_num] at hN
    have : (1152 * 2 ^ 60 : ℝ) * (1 / (1152 * 2 ^ 60) * N) = N := by field_simp
    nlinarith
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (ev1.and ev2)
  refine ⟨1 / 64, by norm_num, max (max N₁ N₂) 12, fun N hN hodd ↦ ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN12 : 12 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨hlogB, hpoly⟩ := hN₂ N hN2
  have hmaj := hmajC N hN1
  -- the size parameters
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hrp : Real.log N ^ (80 : ℝ) = Real.log N ^ (80 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have hlam_eq : 1 + Real.log (2 * N) = 1 + Real.log 2 + Real.log N := by
    rw [Real.log_mul (by norm_num) hn0.ne']; ring
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ℓ := Real.log N with hℓ
  set lam := 1 + Real.log (2 * N) with hlam
  have hB1 : (100000 : ℝ) ≤ B := by linarith
  have hℓlam : ℓ ≤ lam := by linarith
  have hlam2ℓ : lam ≤ 2 * ℓ := by linarith
  have hlamB : B ≤ lam := by linarith
  have hlam1 : 1 ≤ lam := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hlam0 : 0 < lam := by linarith
  -- `P = ⌊λ¹²⌋`
  set P : ℕ := ⌊lam ^ 12⌋₊ with hPdef
  have hl12 : (512 : ℝ) ≤ lam ^ 12 := by
    have : lam ≤ lam ^ 12 := le_self_pow₀ hlam1 (by norm_num)
    linarith
  have hPle : (P : ℝ) ≤ lam ^ 12 := Nat.floor_le (by positivity)
  have hPge : lam ^ 12 / 2 ≤ P := by
    have := Nat.lt_floor_add_one (lam ^ 12)
    linarith
  have hP256r : (256 : ℝ) ≤ P := by linarith
  have hP256 : 256 ≤ P := by exact_mod_cast hP256r
  have hP2 : 2 ≤ P := by omega
  have hP1 : 1 ≤ P := by omega
  have hPr0 : (0 : ℝ) < P := by linarith
  -- `2P⁵ < N`
  have hlam60 : lam ^ 60 ≤ 2 ^ 60 * ℓ ^ 60 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hlam0.le hlam2ℓ 60
  have hP60 : (P : ℝ) ^ 5 ≤ lam ^ 60 := by
    calc (P : ℝ) ^ 5 ≤ (lam ^ 12) ^ 5 := pow_le_pow_left₀ hPr0.le hPle 5
      _ = lam ^ 60 := by rw [← pow_mul]
  have hpoly' : 1152 * lam ^ 60 ≤ N := by linarith
  have hPN : 2 * P ^ 5 < N := by
    have : (2 : ℝ) * (P : ℝ) ^ 5 < N := by
      have : 0 < lam ^ 60 := by positivity
      linarith
    exact_mod_cast this
  have hLP : 2 * P ^ 3 * P ^ 2 < N := by
    have : 2 * P ^ 3 * P ^ 2 = 2 * P ^ 5 := by ring
    omega
  -- the minor and major arc bounds
  set M := 2 * N + 1 with hMdef
  set Smax : ℝ := 173 * lam ^ 3 * N / Real.sqrt P with hSmax
  set E : ℝ := C * N / Real.log N ^ (80 : ℝ) with hEdef
  set δ : ℝ := P * (E * (1 + 2 * Real.pi * ((P ^ 3 : ℕ) : ℝ))) + P * Real.log N with hδdef
  have hS0 : 0 ≤ Smax := by positivity
  have hE0 : 0 ≤ E := by rw [hEdef, hrp]; positivity
  have hδ0 : 0 ≤ δ := by
    have := Real.pi_pos
    positivity
  have hmin : ∀ j ∈ minor M N (P ^ 3) P, ‖S N (j / M)‖ ≤ Smax := fun j hj ↦
    norm_S_minor_le hP2 hPN hj
  have hmaj' : ∀ x ∈ arcIdx P, ∀ j ∈ arc M N (P ^ 3) x,
      ‖S N (j / M) - cq x.1 * T N (j / M - x.2 / x.1)‖ ≤ δ := fun x hx j hj ↦
    norm_major_le (by omega) hmaj hC.le hx hj
  have hcore := M_R_ge (M := M) (by omega) hP1 hLP (Nat.one_le_pow _ _ (by omega)) hS0 hδ0
    hmin hmaj'
  -- singular series, `K₃` and `∑ Λ²`
  have hsing : 1 / 2 ≤ (∑ q ∈ Icc 1 P, cq q ^ 3 * ram q (-(N : ℤ))).re :=
    re_singular_ge hodd hP256
  have hK3 := K3_ge_sq N (by omega)
  have hΛ2 : Λ2 N ≤ N * lam ^ 2 := (Λ2_le N).trans (by gcongr)
  have hm0 : (0 : ℝ) < (M : ℝ) := by positivity
  -- the error terms
  have hδle : δ ≤ 8 * (C * N / ℓ ^ 80) * (P : ℝ) ^ 4 + P * lam := by
    have hP3 : (1 : ℝ) ≤ ((P ^ 3 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
    have hL8 : 1 + 2 * Real.pi * ((P ^ 3 : ℕ) : ℝ) ≤ 8 * (P : ℝ) ^ 3 := by
      have hpi : 2 * Real.pi ≤ 7 := by have := Real.pi_lt_d2; linarith
      push_cast at hP3 ⊢
      have : 2 * Real.pi * (P : ℝ) ^ 3 ≤ 7 * (P : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hpi (by positivity)
      linarith
    have h1 : (P : ℝ) * (E * (1 + 2 * Real.pi * ((P ^ 3 : ℕ) : ℝ))) ≤ P * (E * (8 * P ^ 3)) := by
      gcongr
    have h2 : (P : ℝ) * Real.log N ≤ P * lam := by gcongr
    rw [hEdef, hrp] at h1
    calc δ = (P : ℝ) * (C * N / ℓ ^ 80 * (1 + 2 * Real.pi * ((P ^ 3 : ℕ) : ℝ))) +
          P * Real.log N := by rw [hδdef, hEdef, hrp]
      _ ≤ P * (C * N / ℓ ^ 80 * (8 * P ^ 3)) + P * lam := add_le_add h1 h2
      _ = 8 * (C * N / ℓ ^ 80) * (P : ℝ) ^ 4 + P * lam := by ring
  have hK6 : 24 * 384 * C * 2 ^ 80 ≤ lam ^ 6 := by
    have : lam ≤ lam ^ 6 := le_self_pow₀ hlam1 (by norm_num)
    linarith
  have hT1 := err_minor_le (m := (M : ℝ)) (by linarith) hPge hn0 hm0 hΛ2
  have hT2 := err_major_le (m := (M : ℝ)) hlam1 hlam2ℓ hPr0 hPle hC.le hK6 hpoly' hn0 hm0 hΛ2
    hδ0 hδle
  have hT3 := err_tail_le (m := (M : ℝ)) (n := (N : ℝ)) (by linarith : (96 : ℝ) ≤ P) hn0 hm0
  -- the main term
  have hmain : (M : ℝ) * (N : ℝ) ^ 2 / 32 ≤
      M * K3 N * (∑ q ∈ Icc 1 P, cq q ^ 3 * ram q (-(N : ℤ))).re := by
    have hK30 : 0 ≤ K3 N := le_trans (by positivity) hK3
    calc (M : ℝ) * (N : ℝ) ^ 2 / 32 = M * ((N : ℝ) ^ 2 / 16) * (1 / 2) := by ring
      _ ≤ M * K3 N * (1 / 2) := by gcongr
      _ ≤ M * K3 N * (∑ q ∈ Icc 1 P, cq q ^ 3 * ram q (-(N : ℤ))).re := by gcongr
  have hT3' : (P : ℝ) ^ 2 * ((N : ℝ) / (2 * ((P ^ 3 : ℕ) : ℝ)) * (M * N)) ≤
      (M : ℝ) * (N : ℝ) ^ 2 / 192 := by
    push_cast; exact hT3
  have hfinal : (M : ℝ) * ((N : ℝ) ^ 2 / 64) ≤ M * R N := by linarith
  have := le_of_mul_le_mul_left hfinal hm0
  linarith

/-- **Vinogradov's three-primes theorem**, assuming the prime number theorem with a
log-power error term: every sufficiently large odd number is a sum of three primes. -/
theorem threePrimes_of_PNT (hPNT : PNTStatement) : ThreePrimesStatement :=
  threePrimes_of_R_lower (R_lower_of_PNT hPNT)

end ThreePrimes
