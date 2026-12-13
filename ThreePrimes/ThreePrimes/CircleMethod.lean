/-
The discrete circle method for sums of three primes.
-/
import Mathlib

/-!
# The circle method, discrete form

Write `e(x) = exp(2πix)`, `S(N, α) = ∑_{n ≤ N} Λ(n) e(nα)` and
`R(N) = ∑_{a + b + c = N} Λ(a) Λ(b) Λ(c)` (with `1 ≤ a, b, c ≤ N`).

Instead of integrating over the circle we sum over the `M`-th roots of unity, `M > 2N`:

* `sum_e_int_mul_div`: `∑_{j < M} e(kj/M) = M` if `M ∣ k` and `0` otherwise.
* `circle_identity`: `M · R(N) = ∑_{j < M} S(N, j/M)³ e(-Nj/M)`.
* `parseval`: `∑_{j < M} |S(N, j/M)|² = M ∑_{n ≤ N} Λ(n)²` for `M > N`.

This keeps the whole argument finite: no measure theory is needed, and the major and minor
arcs become sets of `j`.
-/

open Finset Complex ArithmeticFunction

namespace ThreePrimes

/-- `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * x)

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ofReal_add]
  rw [← Complex.exp_add]
  ring_nf

theorem e_zero : e 0 = 1 := by simp [e]

theorem e_neg (x : ℝ) : e (-x) = (starRingEnd ℂ) (e x) := by
  simp only [e, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, ofReal_neg]
  ring

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, Complex.norm_exp]
  simp

/-- `S(N, α) = ∑_{1 ≤ n ≤ N} Λ(n) e(nα)`. -/
noncomputable def S (N : ℕ) (α : ℝ) : ℂ := ∑ n ∈ Icc 1 N, (Λ n : ℂ) * e (n * α)

/-- `R(N) = ∑_{a + b + c = N} Λ(a) Λ(b) Λ(c)`. -/
noncomputable def R (N : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
    if a + b + c = N then Λ a * Λ b * Λ c else 0

theorem R_nonneg (N : ℕ) : 0 ≤ R N := by
  unfold R
  refine sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ sum_nonneg fun c _ ↦ ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) vonMangoldt_nonneg
  · exact le_rfl

/-- Orthogonality of additive characters modulo `M`. -/
theorem sum_e_int_mul_div {M : ℕ} (hM : 0 < M) (k : ℤ) :
    ∑ j ∈ range M, e (k * j / M) = if (M : ℤ) ∣ k then (M : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * I / M) with hζdef
  have hζ : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM.ne'
  have he : ∀ j : ℕ, e (k * j / M) = (ζ ^ k) ^ j := by
    intro j
    rw [← zpow_natCast, ← zpow_mul, hζdef, ← Complex.exp_int_mul, e]
    congr 1
    push_cast
    ring
  simp_rw [he]
  split_ifs with hdvd
  · rw [(hζ.zpow_eq_one_iff_dvd k).2 hdvd]
    simp
  · have hne : ζ ^ k ≠ 1 := fun h ↦ hdvd ((hζ.zpow_eq_one_iff_dvd k).1 h)
    rw [geom_sum_eq hne, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hζ.pow_eq_one, one_zpow, sub_self, zero_div]

/-- For `|k| < M`, `M ∣ k` only when `k = 0`. -/
theorem dvd_iff_eq_zero_of_abs_lt {M : ℕ} {k : ℤ} (hk : |k| < M) : (M : ℤ) ∣ k ↔ k = 0 := by
  constructor
  · rintro ⟨m, rfl⟩
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · exfalso
      rw [abs_mul] at hk
      have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
      have hM : (0 : ℤ) ≤ |(M : ℤ)| := abs_nonneg _
      nlinarith [abs_of_nonneg (show (0 : ℤ) ≤ M by positivity)]
  · rintro rfl
    exact dvd_zero _

/-- The summand of `S³ e(-Nα)` at `α = j/M`. -/
theorem S_cube_mul_e (N M j : ℕ) :
    S N (j / M) ^ 3 * e (-(N * j / M)) =
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
        ((Λ a * Λ b * Λ c : ℝ) : ℂ) * e (((a : ℝ) + b + c - N) * j / M) := by
  simp only [S, pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
  have : (((a : ℝ) + b + c - N) * j / M) =
      a * (j / M) + b * (j / M) + c * (j / M) + -(N * j / M) := by
    ring
  rw [this, e_add, e_add, e_add]
  push_cast
  ring

/-- **The circle method identity**: `M R(N) = ∑_{j < M} S(N, j/M)³ e(-Nj/M)` for `M > 2N`. -/
theorem circle_identity {N M : ℕ} (hM : 2 * N < M) :
    (M : ℂ) * R N = ∑ j ∈ range M, S N (j / M) ^ 3 * e (-(N * j / M)) := by
  have hM0 : 0 < M := by omega
  simp_rw [S_cube_mul_e]
  rw [sum_comm]
  simp_rw [sum_comm (s := range M) (γ := ℕ)]
  simp_rw [← mul_sum]
  have key : ∀ a ∈ Icc 1 N, ∀ b ∈ Icc 1 N, ∀ c ∈ Icc 1 N,
      ∑ j ∈ range M, e (((a : ℝ) + b + c - N) * j / M) =
        if a + b + c = N then (M : ℂ) else 0 := by
    intro a ha b hb c hc
    simp only [mem_Icc] at ha hb hc
    have := sum_e_int_mul_div hM0 (a + b + c - N : ℤ)
    push_cast at this ⊢
    rw [this]
    have habs : |((a : ℤ) + b + c - N)| < M := by
      rw [abs_lt]
      constructor <;> omega
    by_cases h : a + b + c = N
    · have : (a : ℤ) + b + c - N = 0 := by omega
      simp [h, this]
    · have : ¬ (M : ℤ) ∣ (a : ℤ) + b + c - N := by
        rw [dvd_iff_eq_zero_of_abs_lt habs]; omega
      simp [h, this]
  rw [R]
  push_cast [Complex.ofReal_sum]
  rw [mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun c hc ↦ ?_
  rw [key a ha b hb c hc]
  split_ifs <;> simp; ring

/-- **Parseval**: `∑_{j < M} |S(N, j/M)|² = M ∑_{n ≤ N} Λ(n)²` for `M > N`. -/
theorem parseval {N M : ℕ} (hM : N < M) :
    ∑ j ∈ range M, ‖S N (j / M)‖ ^ 2 = M * ∑ n ∈ Icc 1 N, Λ n ^ 2 := by
  have hM0 : 0 < M := by omega
  apply Complex.ofReal_injective
  push_cast
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [← Complex.ofReal_pow, hsq]
  have hS : ∀ j : ℕ, S N (j / M) * (starRingEnd ℂ) (S N (j / M)) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
        ((Λ m * Λ n : ℝ) : ℂ) * e (((m - n : ℤ) : ℝ) * j / M) := by
    intro j
    simp only [S, map_sum, map_mul, Complex.conj_ofReal, sum_mul_sum]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
    have : (((m - n : ℤ) : ℝ) * j / M) = m * (j / M) + -(n * (j / M)) := by
      push_cast
      ring
    rw [this, e_add, e_neg]
    push_cast
    ring
  simp_rw [hS]
  rw [sum_comm]
  simp_rw [sum_comm (s := range M) (γ := ℕ)]
  simp_rw [← mul_sum]
  rw [mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hinner : ∀ n ∈ Icc 1 N, ((Λ m * Λ n : ℝ) : ℂ) *
      ∑ j ∈ range M, e (((m - n : ℤ) : ℝ) * j / M) =
        if n = m then (M : ℂ) * ((Λ m ^ 2 : ℝ) : ℂ) else 0 := by
    intro n hn
    simp only [mem_Icc] at hm hn
    have := sum_e_int_mul_div hM0 (m - n : ℤ)
    push_cast at this ⊢
    rw [this]
    have habs : |((m : ℤ) - n)| < M := by
      rw [abs_lt]
      constructor <;> omega
    by_cases h : n = m
    · subst h
      simp only [sub_self, dvd_zero, if_true]
      ring
    · have : ¬ (M : ℤ) ∣ (m : ℤ) - n := by
        rw [dvd_iff_eq_zero_of_abs_lt habs]; omega
      simp [this, h]
  rw [sum_congr rfl hinner, sum_ite_eq' (Icc 1 N) m, if_pos hm]

end ThreePrimes
