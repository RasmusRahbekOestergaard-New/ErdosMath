/-
Vinogradov's bound for `∑ Λ(n) e(nα)` on the minor arcs.
-/
import ThreePrimes.TypeII
import ElliottHalberstam.TypeII
import ElliottHalberstam.TypeIIEstimate

/-!
# Vinogradov's minor-arc bound

Vaughan's identity `Λ = Λ_{≤V} + μ_{≤U} * log − μ_{≤U} * Λ_{≤V} * 1 + μ_{>U} * Λ_{>V} * 1`
(`vaughan_identity` in the Elliott–Halberstam folder) splits `S(N, α) = ∑_{n ≤ N} Λ(n) e(nα)`
into four sums (`S_vaughan`):

* the first is at most `V log N` (`norm_sum_low_le`);
* the second and third are type I sums (`norm_sum_typeI_log_le`, `norm_sum_typeI_conv_le`);
* the fourth is a type II sum: split dyadically in `m`, each block is bounded by Davenport's
  `typeII_sq_le` (`norm_sum_typeII_le`).

The result (`norm_S_le`) holds for all `1 ≤ U, V` with `UV ≤ N`, when `|α − a/q| ≤ 1/q²`,
`(a, q) = 1`, `q ≥ 2`:

`|S(N, α)| ≤ V log N + 4 log(N+1) · TI(U) + log(N+1) · TI(UV) + (log₂ N + 1) log N √(N W)`,

with `TI(U) = (4U/q + 1) 4q(1 + log 2q) + 4q + (8N/q)(1 + log U)` and
`W = 8N/q + 16N(1 + log 2q)/U + 2N/V + 4q(1 + log 2q)`.  With `U = V = N^{2/5}` this is
`≪ (N/√q + N^{4/5} + √(Nq)) (log N)^3`.
-/

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ThreePrimes

/-- The type I quantity. -/
noncomputable def TI (q N U : ℕ) : ℝ :=
  (4 * U / q + 1) * (4 * q * (1 + Real.log (2 * q))) + 4 * q + 8 * N / q * (1 + Real.log U)

/-- The type II quantity. -/
noncomputable def WII (q N U V : ℕ) : ℝ :=
  8 * N / q + 16 * N * (1 + Real.log (2 * q)) / U + 2 * N / V + 4 * q * (1 + Real.log (2 * q))

theorem S_eq_sum_Ioc (N : ℕ) (α : ℝ) : S N α = ∑ n ∈ Ioc 0 N, (Λ n : ℂ) * e (n * α) := by
  rw [S]
  congr 1

/-- Vaughan's identity applied to `S(N, α)`. -/
theorem S_vaughan (N U V : ℕ) (α : ℝ) :
    S N α = ∑ n ∈ Ioc 0 N, (low Λ V n : ℂ) * e (n * α)
      + ∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log) n : ℂ) * e (n * α)
      - ∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * low Λ V *
          (ζ : ArithmeticFunction ℝ)) n : ℂ) * e (n * α)
      + ∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
          (ζ : ArithmeticFunction ℝ)) n : ℂ) * e (n * α) := by
  rw [S_eq_sum_Ioc]
  have hn : ∀ n, (Λ n : ℂ) = (low Λ V n : ℂ) + ((low (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log) n : ℂ)
      - ((low (μ : ArithmeticFunction ℝ) U * low Λ V * (ζ : ArithmeticFunction ℝ)) n : ℂ)
      + ((high (μ : ArithmeticFunction ℝ) U * high Λ V * (ζ : ArithmeticFunction ℝ)) n : ℂ) := by
    intro n
    have := congrArg (fun f : ArithmeticFunction ℝ ↦ f n) (vaughan_identity U V)
    simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply] at this
    rw [this]
    push_cast
    ring
  simp only [hn, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]

theorem vonMangoldt_le_log_of_le' {n N : ℕ} (hn : n ≤ N) : Λ n ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp only [ArithmeticFunction.map_zero]
    exact Real.log_natCast_nonneg N
  · exact vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn))

/-- The first term: `|∑_{n ≤ N} Λ_{≤V}(n) e(nα)| ≤ V log N`. -/
theorem norm_sum_low_le (N V : ℕ) (α : ℝ) :
    ‖∑ n ∈ Ioc 0 N, (low Λ V n : ℂ) * e (n * α)‖ ≤ V * Real.log N := by
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  calc ‖∑ n ∈ Ioc 0 N, (low Λ V n : ℂ) * e (n * α)‖
      ≤ ∑ n ∈ Ioc 0 N, ‖(low Λ V n : ℂ) * e (n * α)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc 0 N, if n ≤ V then Real.log N else 0 := by
        refine sum_le_sum fun n hn ↦ ?_
        simp only [mem_Ioc] at hn
        rw [norm_mul, norm_e, mul_one, Complex.norm_real, low_apply]
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
          exact vonMangoldt_le_log_of_le' hn.2
        · simp
    _ = ((Ioc 0 N).filter (· ≤ V)).card * Real.log N := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ V * Real.log N := by
        apply mul_le_mul_of_nonneg_right _ hlog
        have : (Ioc 0 N).filter (· ≤ V) ⊆ Ioc 0 V := by
          intro n hn
          simp only [mem_filter, mem_Ioc] at hn ⊢
          omega
        have := card_le_card this
        simp only [Nat.card_Ioc, Nat.sub_zero] at this
        exact_mod_cast this

theorem e_mul_comm (m k : ℕ) (α : ℝ) : e (((m * k : ℕ) : ℝ) * α) = e (k * (α * m)) := by
  congr 1
  push_cast
  ring

theorem norm_moebius_le_one (m : ℕ) : ‖((μ : ArithmeticFunction ℝ) m : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, intCoe_apply]
  exact_mod_cast abs_moebius_le_one

/-- The type I sum with `log`. -/
theorem norm_sum_typeI_log_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U : ℕ} (hN : 1 ≤ N) (hU : U ≤ N) :
    ‖∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log) n : ℂ) * e (n * α)‖ ≤
      4 * Real.log (N + 1) * TI q N U := by
  have hlogN : 0 < Real.log (N + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  set G : ℕ → ℝ := fun m ↦ ‖∑ k ∈ Ioc 0 (N / m), (Real.log k : ℂ) * e (k * (α * m))‖ with hG
  rw [sum_conv_mul_weight]
  have h1 : ‖∑ m ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U m : ℝ) : ℂ) *
      ∑ k ∈ Ioc 0 (N / m), ((log k : ℝ) : ℂ) * e (((m * k : ℕ) : ℝ) * α)‖ ≤
        ∑ m ∈ Ioc 0 U, G m := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Ioc 0 N, ‖((low (μ : ArithmeticFunction ℝ) U m : ℝ) : ℂ) *
          ∑ k ∈ Ioc 0 (N / m), ((log k : ℝ) : ℂ) * e (((m * k : ℕ) : ℝ) * α)‖
        ≤ ∑ m ∈ Ioc 0 N, if m ≤ U then G m else 0 := by
          refine sum_le_sum fun m _ ↦ ?_
          rw [norm_mul, low_apply]
          simp only [log_apply, e_mul_comm]
          split_ifs
          · exact mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le_one m)
          · simp
      _ = ∑ m ∈ Ioc 0 U, G m := by
          rw [← sum_filter]
          congr 1
          ext m
          simp only [mem_filter, mem_Ioc]
          omega
  refine h1.trans ?_
  apply sum_typeI_le hq hcop hα (by positivity) G
  · intro m hm
    simp only [mem_Ioc] at hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1
    have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm.2.trans hU
    have hX : ((N / m : ℕ) : ℝ) ≤ N / m := Nat.cast_div_le
    have hX1 : ((N / m : ℕ) : ℝ) + 1 ≤ 2 * (N / m) := by
      have : (1 : ℝ) ≤ N / m := by rw [le_div_iff₀ hm0]; linarith
      linarith
    have hXN : ((N / m : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N m
    have hlog : Real.log ((N / m : ℕ) + 1) ≤ Real.log (N + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog0 : 0 ≤ Real.log ((N / m : ℕ) + 1) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ (N / m : ℕ) := by positivity
      linarith)
    calc G m ≤ ((N / m : ℕ) + 1) * (2 * Real.log ((N / m : ℕ) + 1)) := norm_sum_log_e_le _ _
      _ ≤ (2 * (N / m)) * (2 * Real.log (N + 1)) := by gcongr
      _ = 4 * Real.log (N + 1) * (N / m) := by ring
  · intro m hm
    simp only [mem_Ioc] at hm
    have hXN : ((N / m : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N m
    have hlog : Real.log ((N / m : ℕ) + 1) ≤ Real.log (N + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have := norm_sum_log_e_mul_distInt_le (N / m) (α * m)
    have h0 : 0 ≤ G m * distInt (α * m) := mul_nonneg (norm_nonneg _) (distInt_nonneg _)
    calc G m * distInt (α * m) ≤ Real.log (N + 1) := by nlinarith
      _ ≤ 4 * Real.log (N + 1) := by linarith

/-- The coefficients `μ_{≤U} * Λ_{≤V}`: bounded by `log m`. -/
theorem norm_lowconv_le (U V m : ℕ) :
    |(low (μ : ArithmeticFunction ℝ) U * low Λ V) m| ≤ Real.log m := by
  rw [mul_apply, ← vonMangoldt_sum, ← Nat.sum_divisorsAntidiagonal' (f := fun _ b ↦ Λ b)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul, low_apply, low_apply]
  have h1 : |(if x.1 ≤ U then (μ : ArithmeticFunction ℝ) x.1 else 0)| ≤ 1 := by
    split_ifs
    · rw [intCoe_apply]; exact_mod_cast abs_moebius_le_one
    · simp
  have h2 : |(if x.2 ≤ V then Λ x.2 else 0)| ≤ Λ x.2 := by
    split_ifs
    · rw [abs_of_nonneg vonMangoldt_nonneg]
    · simp [vonMangoldt_nonneg]
  calc _ ≤ 1 * Λ x.2 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = Λ x.2 := one_mul _

theorem lowconv_eq_zero (U V m : ℕ) (hm : U * V < m) :
    (low (μ : ArithmeticFunction ℝ) U * low Λ V) m = 0 := by
  rw [mul_apply]
  refine sum_eq_zero fun x hx ↦ ?_
  have hx' := (Nat.mem_divisorsAntidiagonal.1 hx).1
  rw [low_apply, low_apply]
  by_cases h1 : x.1 ≤ U
  · by_cases h2 : x.2 ≤ V
    · exfalso
      have := Nat.mul_le_mul h1 h2
      omega
    · simp [h2]
  · simp [h1]

/-- The type I sum `μ_{≤U} * Λ_{≤V} * 1`. -/
theorem norm_sum_typeI_conv_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U V : ℕ} (hN : 1 ≤ N) (hUV : U * V ≤ N) :
    ‖∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * low Λ V *
        (ζ : ArithmeticFunction ℝ)) n : ℂ) * e (n * α)‖ ≤
      Real.log (N + 1) * TI q N (U * V) := by
  have hlogN : 0 < Real.log (N + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  set c := low (μ : ArithmeticFunction ℝ) U * low Λ V with hc
  set G : ℕ → ℝ := fun m ↦ |c m| * ‖∑ k ∈ Ioc 0 (N / m), e (k * (α * m))‖ with hG
  rw [sum_conv_mul_weight]
  have hzeta : ∀ m, ∑ k ∈ Ioc 0 (N / m), (((ζ : ArithmeticFunction ℝ) k : ℝ) : ℂ) *
      e (((m * k : ℕ) : ℝ) * α) = ∑ k ∈ Ioc 0 (N / m), e (k * (α * m)) := by
    intro m
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [mem_Ioc] at hk
    rw [natCoe_apply, zeta_apply, if_neg (by omega), e_mul_comm]
    simp
  simp_rw [hzeta]
  have h1 : ‖∑ m ∈ Ioc 0 N, ((c m : ℝ) : ℂ) * ∑ k ∈ Ioc 0 (N / m), e (k * (α * m))‖ ≤
      ∑ m ∈ Ioc 0 (U * V), G m := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    calc ∑ m ∈ Ioc 0 N, ‖((c m : ℝ) : ℂ) * ∑ k ∈ Ioc 0 (N / m), e (k * (α * m))‖
        = ∑ m ∈ Ioc 0 N, if m ≤ U * V then G m else 0 := by
          refine sum_congr rfl fun m _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          split_ifs with h
          · rfl
          · rw [lowconv_eq_zero U V m (by omega)]; simp
      _ = ∑ m ∈ Ioc 0 (U * V), G m := by
          rw [← sum_filter]
          congr 1
          ext m
          simp only [mem_filter, mem_Ioc]
          omega
  refine h1.trans ?_
  apply sum_typeI_le hq hcop hα hlogN G
  · intro m hm
    simp only [mem_Ioc] at hm
    have hmN : m ≤ N := hm.2.trans hUV
    have hc1 : |c m| ≤ Real.log (N + 1) := (norm_lowconv_le U V m).trans
      (Real.log_le_log (by exact_mod_cast hm.1) (by
        have : (m : ℝ) ≤ N := by exact_mod_cast hmN
        linarith))
    have hgeo := norm_sum_Ioc_e_le 0 (N / m) (α * m)
    simp only [Nat.sub_zero] at hgeo
    have hX : ((N / m : ℕ) : ℝ) ≤ N / m := Nat.cast_div_le
    calc G m ≤ Real.log (N + 1) * ((N / m : ℕ) : ℝ) :=
          mul_le_mul hc1 hgeo (norm_nonneg _) hlogN.le
      _ ≤ Real.log (N + 1) * (N / m) := mul_le_mul_of_nonneg_left hX hlogN.le
  · intro m hm
    simp only [mem_Ioc] at hm
    have hmN : m ≤ N := hm.2.trans hUV
    have hc1 : |c m| ≤ Real.log (N + 1) := (norm_lowconv_le U V m).trans
      (Real.log_le_log (by exact_mod_cast hm.1) (by
        have : (m : ℝ) ≤ N := by exact_mod_cast hmN
        linarith))
    have hgeo := norm_sum_Ioc_e_mul_distInt_le 0 (N / m) (α * m)
    have h0 : 0 ≤ ‖∑ k ∈ Ioc 0 (N / m), e (k * (α * m))‖ * distInt (α * m) :=
      mul_nonneg (norm_nonneg _) (distInt_nonneg _)
    calc G m * distInt (α * m) =
          |c m| * (‖∑ k ∈ Ioc 0 (N / m), e (k * (α * m))‖ * distInt (α * m)) := by
            simp only [hG]; ring
      _ ≤ Real.log (N + 1) * 1 := mul_le_mul hc1 (by linarith) h0 hlogN.le
      _ = Real.log (N + 1) := mul_one _

/-- The real inequality behind one dyadic block of the type II sum. -/
theorem typeII_block_real {N U V q : ℕ} (hq : 2 ≤ q) (hU : 1 ≤ U) (hV : 1 ≤ V) {M k : ℝ}
    (hM0 : 0 < M) (hk0 : 0 ≤ k) (hMk : M * k ≤ N) (hMU : (U : ℝ) ≤ M) (hMV : M * V ≤ N) :
    M * k * ((4 * k / q + 1) * (2 * M + 4 * q * (1 + Real.log (2 * q)))) ≤ N * WII q N U V := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV
  set l := Real.log (2 * q)
  have hl : 0 ≤ l := Real.log_nonneg (by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith)
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hMk0 : 0 ≤ M * k := by positivity
  have e1 : M * k * ((4 * k / q + 1) * (2 * M + 4 * q * (1 + l))) =
      8 * (M * k) ^ 2 / q + 16 * ((M * k) * k) * (1 + l) + 2 * M * (M * k) +
        (M * k) * (4 * q * (1 + l)) := by
    field_simp
    ring
  have e2 : (N : ℝ) * WII q N U V = 8 * N ^ 2 / q + 16 * (N ^ 2 / U) * (1 + l) + 2 * N ^ 2 / V +
      N * (4 * q * (1 + l)) := by
    simp only [WII, l]
    field_simp
  rw [e1, e2]
  have i1 : 8 * (M * k) ^ 2 / q ≤ 8 * N ^ 2 / q := by
    gcongr
  have hkU : k ≤ N / U := by
    rw [le_div_iff₀ hU0]
    nlinarith
  have i2 : 16 * ((M * k) * k) * (1 + l) ≤ 16 * (N ^ 2 / U) * (1 + l) := by
    have : (M * k) * k ≤ N * (N / U) := mul_le_mul hMk hkU hk0 hN0
    have h' : (N : ℝ) * (N / U) = N ^ 2 / U := by ring
    rw [h'] at this
    gcongr
  have i3 : 2 * M * (M * k) ≤ 2 * N ^ 2 / V := by
    have hMV' : M ≤ N / V := by rw [le_div_iff₀ hV0]; linarith
    have : M * (M * k) ≤ (N / V) * N := mul_le_mul hMV' hMk hMk0 (by positivity)
    have h' : (N : ℝ) / V * N = N ^ 2 / V := by ring
    rw [h'] at this
    have : 2 * M * (M * k) = 2 * (M * (M * k)) := by ring
    rw [this, mul_div_assoc]
    linarith
  have i4 : (M * k) * (4 * q * (1 + l)) ≤ N * (4 * q * (1 + l)) := by
    gcongr
  linarith

/-- The type II sum `μ_{>U} * Λ_{>V} * 1`. -/
theorem norm_sum_typeII_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) :
    ‖∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
        (ζ : ArithmeticFunction ℝ)) n : ℂ) * e (n * α)‖ ≤
      (Nat.log 2 N + 1) * (Real.log N * √(N * WII q N U V)) := by
  set b := high Λ V * (ζ : ArithmeticFunction ℝ) with hb
  set F : ℕ → ℂ := fun m ↦ ((high (μ : ArithmeticFunction ℝ) U m : ℝ) : ℂ) *
    ∑ k ∈ Ioc 0 (N / m), ((b k : ℝ) : ℂ) * e (((m * k : ℕ) : ℝ) * α) with hF
  set J := Nat.log 2 N + 1 with hJ
  have hNJ : N < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) N
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rw [mul_assoc, sum_conv_mul_weight]
  -- restrict to `U < m ≤ 2^J U`
  have hF0 : ∀ m, m ≤ U → F m = 0 := by
    intro m hm
    simp only [hF, high_apply, if_pos hm, Complex.ofReal_zero, zero_mul]
  have hF1 : ∀ m, N < m → F m = 0 := by
    intro m hm
    simp only [hF, Nat.div_eq_of_lt hm, Ioc_self, sum_empty, mul_zero]
  have hrestrict : ∑ m ∈ Ioc 0 N, F m = ∑ m ∈ Ioc U (2 ^ J * U), F m := by
    have h2JU : N ≤ 2 ^ J * U := hNJ.le.trans (Nat.le_mul_of_pos_right _ hU)
    rw [sum_subset (Ioc_subset_Ioc_right (a := 0) h2JU) (fun m hm hm' ↦ by
      simp only [mem_Ioc, not_and, not_le] at hm hm'
      exact hF1 m (hm' hm.1))]
    rw [← sum_Ioc_consecutive F (Nat.zero_le U) (Nat.le_mul_of_pos_left U (by positivity))]
    rw [sum_eq_zero (fun m hm ↦ hF0 m (mem_Ioc.1 hm).2), zero_add]
  rw [show (∑ m ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U m : ℝ) : ℂ) *
      ∑ k ∈ Ioc 0 (N / m), ((b k : ℝ) : ℂ) * e (((m * k : ℕ) : ℝ) * α)) = ∑ m ∈ Ioc 0 N, F m
      from rfl, hrestrict, ← sum_dyadic F U J]
  refine (norm_sum_le _ _).trans ?_
  have hblock : ∀ j ∈ range J, ‖∑ m ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), F m‖ ≤
      Real.log N * √(N * WII q N U V) := by
    intro j _
    set M₁ := 2 ^ j * U with hM₁
    have hM1 : 1 ≤ M₁ := Nat.one_le_iff_ne_zero.2 (by positivity)
    set b' : ℕ → ℂ := fun k ↦ if k ≤ N then ((b k : ℝ) : ℂ) else 0 with hb'
    have hinner : ∀ m ∈ Ioc M₁ (2 * M₁), F m = ((high (μ : ArithmeticFunction ℝ) U m : ℝ) : ℂ) *
        ∑ k ∈ Ioc 0 (N / m), b' k * e (((m * k : ℕ) : ℝ) * α) := by
      intro m hm
      simp only [hF]
      congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      simp only [mem_Ioc] at hk
      have : k ≤ N := hk.2.trans (Nat.div_le_self N m)
      simp only [hb', if_pos this]
    rw [sum_congr rfl hinner]
    by_cases hKV : N / M₁ ≤ V
    · -- the block vanishes
      have : ∀ m ∈ Ioc M₁ (2 * M₁), ((high (μ : ArithmeticFunction ℝ) U m : ℝ) : ℂ) *
          ∑ k ∈ Ioc 0 (N / m), b' k * e (((m * k : ℕ) : ℝ) * α) = 0 := by
        intro m hm
        simp only [mem_Ioc] at hm
        rw [sum_eq_zero, mul_zero]
        intro k hk
        simp only [mem_Ioc] at hk
        have hkV : k ≤ V := hk.2.trans ((Nat.div_le_div_left hm.1.le (by omega)).trans hKV)
        simp only [hb', hb, high_vonMangoldt_mul_zeta_eq_zero hkV]
        simp
      rw [sum_eq_zero this, norm_zero]
      positivity
    · push Not at hKV
      have hMV : (V + 1) * M₁ ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 hKV
      have hb'le : ∀ k, ‖b' k‖ ≤ Real.log N := by
        intro k
        simp only [hb']
        split_ifs with hk
        · rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (high_vonMangoldt_mul_zeta_nonneg V k)]
          refine (high_vonMangoldt_mul_zeta_le V k).trans ?_
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · simp only [Nat.cast_zero, Real.log_zero]; exact hlogN
          · exact Real.log_le_log (by exact_mod_cast hk0) (by exact_mod_cast hk)
        · simp [hlogN]
      have hsq := typeII_sq_le hq hcop hα N M₁ (2 * M₁) hM1
        (fun m ↦ ((high (μ : ArithmeticFunction ℝ) U m : ℝ) : ℂ)) b'
        (A := 1) (B := Real.log N) (fun m ↦ by
          simp only [high_apply]
          split_ifs
          · simp
          · exact norm_moebius_le_one m) hb'le
      have h2M : (2 * M₁ - M₁ : ℕ) = M₁ := by omega
      rw [h2M] at hsq
      set K := N / M₁ with hK
      have hM0 : (0 : ℝ) < M₁ := by exact_mod_cast hM1
      have hMk : (M₁ : ℝ) * K ≤ N := by
        have := Nat.div_mul_le_self N M₁
        rw [mul_comm]
        exact_mod_cast this
      have hMU : (U : ℝ) ≤ M₁ := by
        have : U ≤ M₁ := Nat.le_mul_of_pos_left U (by positivity)
        exact_mod_cast this
      have hMV' : (M₁ : ℝ) * V ≤ N := by
        have : M₁ * V ≤ N := by nlinarith
        exact_mod_cast this
      have hreal := typeII_block_real hq hU hV hM0 (by positivity) hMk hMU hMV'
      have hl : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by
        have : (2 : ℝ) ≤ q := by exact_mod_cast hq
        linarith)
      have hW : 0 ≤ (N : ℝ) * WII q N U V := le_trans (by positivity) hreal
      have hbound : ‖∑ m ∈ Ioc M₁ (2 * M₁), ((high (μ : ArithmeticFunction ℝ) U m : ℝ) : ℂ) *
          ∑ k ∈ Ioc 0 (N / m), b' k * e (((m * k : ℕ) : ℝ) * α)‖ ^ 2 ≤
            (Real.log N * √(N * WII q N U V)) ^ 2 := by
        refine hsq.trans ?_
        rw [mul_pow, Real.sq_sqrt hW]
        calc (M₁ : ℝ) * 1 ^ 2 * (Real.log N ^ 2 * K * ((4 * K / q + 1) *
              (2 * M₁ + 4 * q * (1 + Real.log (2 * q)))))
            = Real.log N ^ 2 * ((M₁ : ℝ) * K * ((4 * K / q + 1) *
              (2 * M₁ + 4 * q * (1 + Real.log (2 * q))))) := by ring
          _ ≤ Real.log N ^ 2 * (N * WII q N U V) :=
              mul_le_mul_of_nonneg_left hreal (by positivity)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hbound
  calc ∑ j ∈ range J, ‖∑ m ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), F m‖
      ≤ ∑ _j ∈ range J, Real.log N * √(N * WII q N U V) := sum_le_sum hblock
    _ = (Nat.log 2 N + 1) * (Real.log N * √(N * WII q N U V)) := by
        rw [sum_const, card_range, nsmul_eq_mul, hJ]
        push_cast
        ring

/-- **Vinogradov's bound** for `S(N, α) = ∑_{n ≤ N} Λ(n) e(nα)`, for any `1 ≤ U, V` with
`UV ≤ N`, when `|α − a/q| ≤ 1/q²`, `(a, q) = 1` and `q ≥ 2`. -/
theorem norm_S_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U V : ℕ} (hN : 1 ≤ N) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUV : U * V ≤ N) :
    ‖S N α‖ ≤ V * Real.log N + 4 * Real.log (N + 1) * TI q N U +
      Real.log (N + 1) * TI q N (U * V) +
      (Nat.log 2 N + 1) * (Real.log N * √(N * WII q N U V)) := by
  have hUN : U ≤ N := le_trans (Nat.le_mul_of_pos_right U (by omega)) hUV
  rw [S_vaughan N U V α]
  have h0 := norm_sum_low_le N V α
  have h1 := norm_sum_typeI_log_le hq hcop hα hN hUN
  have h2 := norm_sum_typeI_conv_le hq hcop hα (V := V) hN hUV
  have h3 := norm_sum_typeII_le hq hcop hα (N := N) hU hV
  set A0 := ∑ n ∈ Ioc 0 N, (low Λ V n : ℂ) * e (n * α)
  set A1 := ∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log) n : ℂ) *
    e (n * α)
  set A2 := ∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * low Λ V *
    (ζ : ArithmeticFunction ℝ)) n : ℂ) * e (n * α)
  set A3 := ∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
    (ζ : ArithmeticFunction ℝ)) n : ℂ) * e (n * α)
  have : ‖A0 + A1 - A2 + A3‖ ≤ ‖A0‖ + ‖A1‖ + ‖A2‖ + ‖A3‖ := by
    calc ‖A0 + A1 - A2 + A3‖ ≤ ‖A0 + A1 - A2‖ + ‖A3‖ := norm_add_le _ _
      _ ≤ ‖A0 + A1‖ + ‖A2‖ + ‖A3‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖A0‖ + ‖A1‖ + ‖A2‖ + ‖A3‖ := by gcongr; exact norm_add_le _ _
  linarith

end ThreePrimes
