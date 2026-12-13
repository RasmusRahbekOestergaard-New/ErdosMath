/-
The prime number theorem with error term `x / (log x)^A`.
-/
import ThreePrimes.PNTSums
import ThreePrimes.PsiBounds

/-!
# The prime number theorem with error term

`pnt : PNTStatement`: for every `A > 0`, `|ψ(x) − x| ≤ C x / (log x)^A` for `x > 2`.

From `exists_norm_sum_vmSubLog_le`, `∑_{n ≤ y} (Λ(n) − 1)(log n)^k ≪ y (log y)^{(15/16)(k+1)}`.
Partial summation with the weight `(log n)^{-k}` on `√x < n ≤ x` gives
`∑_{√x < n ≤ x} (Λ(n) − 1) ≪ x (log x)^{(15/16)(k+1) − k}`, which is `≪ x (log x)^{-A}` once
`k ≥ 16 A + 15`.  The terms `n ≤ √x` contribute at most `√x (1 + log x)`.
-/

open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ThreePrimes

open ElliottHalberstam

/-- The bound of `exists_norm_sum_vmSubLog_le` for every cutoff `m ≤ y`. -/
theorem exists_norm_sum_vmSubLog_le_of_le (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ y : ℝ, Real.exp 1 ≤ y → ∀ m : ℕ, (m : ℝ) ≤ y →
      ‖∑ n ∈ Ioc 0 m, vmSubLog k n‖ ≤ C * y * (Real.log y ^ (15 / 16 : ℝ)) ^ (k + 1) := by
  obtain ⟨C, hC, y₁, h⟩ := exists_norm_sum_vmSubLog_le k
  set S₁ : ℝ := ∑ n ∈ Ioc 0 ⌈y₁⌉₊, ‖vmSubLog k n‖ with hS₁
  have hS₁0 : 0 ≤ S₁ := sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨C + S₁ + 1, by positivity, fun y hy m hm ↦ ?_⟩
  have hy1 : 1 ≤ y := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hL1 : 1 ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos 1) hy
    rwa [Real.log_exp] at this
  set Θ : ℝ := (Real.log y ^ (15 / 16 : ℝ)) ^ (k + 1) with hΘ
  have hΘ1 : 1 ≤ Θ := one_le_pow₀ (Real.one_le_rpow hL1 (by norm_num))
  have hyΘ : 1 ≤ y * Θ := one_le_mul_of_one_le_of_one_le hy1 hΘ1
  rcases le_or_gt (m : ℝ) y₁ with hmy | hmy
  · have hmc : m ≤ ⌈y₁⌉₊ := by exact_mod_cast hmy.trans (Nat.le_ceil y₁)
    have h1 : ‖∑ n ∈ Ioc 0 m, vmSubLog k n‖ ≤ S₁ :=
      (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hmc)
        (fun _ _ _ ↦ norm_nonneg _))
    have : (C + S₁ + 1) * y * Θ = (C + S₁ + 1) * (y * Θ) := by ring
    rw [this]; nlinarith
  · rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0; simp only [Ioc_self, sum_empty, norm_zero]
      have : 0 ≤ y * Θ := by linarith
      have : (C + S₁ + 1) * y * Θ = (C + S₁ + 1) * (y * Θ) := by ring
      rw [this]; positivity
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    have h1 := h m hmy.le
    rw [Nat.floor_natCast] at h1
    have hlm : Real.log m ≤ Real.log y := Real.log_le_log (by linarith) hm
    have hlm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
    have h2 : (Real.log m ^ (15 / 16 : ℝ)) ^ (k + 1) ≤ Θ :=
      pow_le_pow_left₀ (Real.rpow_nonneg hlm0 _) (Real.rpow_le_rpow hlm0 hlm (by norm_num)) _
    have h3 : 0 ≤ (Real.log m ^ (15 / 16 : ℝ)) ^ (k + 1) := by positivity
    calc _ ≤ C * m * (Real.log m ^ (15 / 16 : ℝ)) ^ (k + 1) := h1
      _ ≤ C * y * Θ := mul_le_mul (mul_le_mul_of_nonneg_left hm hC.le) h2 h3 (by positivity)
      _ ≤ (C + S₁ + 1) * y * Θ := by
          have : 0 ≤ y * Θ := by linarith
          nlinarith

/-- The weight `(log n)^{-k}`. -/
noncomputable def logInvPow (k : ℕ) (n : ℕ) : ℝ := (Real.log n ^ k)⁻¹

theorem logInvPow_antitone (k : ℕ) {n : ℕ} (hn : 2 ≤ n) : logInvPow k (n + 1) ≤ logInvPow k n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  rw [logInvPow, logInvPow]
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ hl.le (Real.log_le_log (by linarith) ?_) k)
  push_cast; linarith

theorem logInvPow_nonneg (k n : ℕ) : 0 ≤ logInvPow k n := by
  rw [logInvPow]
  exact inv_nonneg.2 (pow_nonneg (Real.log_natCast_nonneg n) k)

set_option maxHeartbeats 1000000 in
/-- `|∑_{n ≤ x} (Λ(n) − 1)| ≤ C x / (log x)^A` for `x ≥ e`. -/
theorem exists_norm_sum_vmSub_le {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, Real.exp 1 ≤ x →
      ‖∑ n ∈ Ioc 0 ⌊x⌋₊, ((Λ n : ℂ) - 1)‖ ≤ C * x / Real.log x ^ A := by
  set k : ℕ := ⌈16 * A⌉₊ + 15 with hk
  have hkA : 16 * A + 15 ≤ (k : ℝ) := by
    rw [hk]; push_cast; linarith [Nat.le_ceil (16 * A)]
  obtain ⟨C₁, hC₁, hpart⟩ := exists_norm_sum_vmSubLog_le_of_le k
  obtain ⟨K, hK, hpoly⟩ := exists_polylog_le_rpow (B := A + 1) (δ := 1 / 2) (by linarith)
    (by norm_num)
  refine ⟨K + 2 ^ (k + 1) * C₁, by positivity, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x with hL
  have hL1 : 1 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  have hL0 : 0 < L := by linarith
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
  have hsx1 : 1 ≤ √x := Real.one_le_sqrt.2 hx1
  have hsxx : √x ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  set a : ℕ := ⌊√x⌋₊ with ha
  set N : ℕ := ⌊x⌋₊ with hN
  have ha1 : 1 ≤ a := by rw [ha]; exact Nat.le_floor (by exact_mod_cast hsx1)
  have haN : a ≤ N := Nat.floor_le_floor hsxx
  have hax : (a : ℝ) ≤ √x := Nat.floor_le (by linarith)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  rw [← sum_Ioc_consecutive _ (Nat.zero_le a) haN]
  refine (norm_add_le _ _).trans ?_
  -- the terms `n ≤ √x`
  have hhead : ‖∑ n ∈ Ioc 0 a, ((Λ n : ℂ) - 1)‖ ≤ K * x / L ^ A := by
    have h1 : ‖∑ n ∈ Ioc 0 a, ((Λ n : ℂ) - 1)‖ ≤ √x * (1 + L) := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ n ∈ Ioc 0 a, ‖(Λ n : ℂ) - 1‖ ≤ 1 + L := by
        intro n hn
        have hn1 : 1 ≤ n := (mem_Ioc.1 hn).1
        have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have hnx : (n : ℝ) ≤ x := ((Nat.cast_le.2 (mem_Ioc.1 hn).2).trans hax).trans hsxx
        have := norm_vmSubLog_le 0 hn1
        rw [vmSubLog, pow_zero, mul_one, zero_add, pow_one] at this
        exact this.trans (by linarith [Real.log_le_log (by linarith) hnx])
      refine (sum_le_sum this).trans ?_
      rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hax (by linarith)
    refine h1.trans ?_
    rw [le_div_iff₀ hLA]
    have h2 := hpoly x hx1
    have h3 : (1 + L) * L ^ A ≤ (2 + L) ^ (A + 1) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
      exact mul_le_mul (Real.rpow_le_rpow hL0.le (by linarith) hA.le) (by linarith)
        (by linarith) (by positivity)
    have h4 : x ^ (1 / 2 : ℝ) = √x := (Real.sqrt_eq_rpow x).symm
    rw [h4] at h2
    have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
    calc √x * (1 + L) * L ^ A = √x * ((1 + L) * L ^ A) := by ring
      _ ≤ √x * (K * √x) := mul_le_mul_of_nonneg_left (h3.trans h2) (by linarith)
      _ = K * (√x * √x) := by ring
      _ = K * x := by rw [hsq]
  -- the terms `√x < n ≤ x`, by partial summation
  set Θ : ℝ := (L ^ (15 / 16 : ℝ)) ^ (k + 1) with hΘ
  have hΘ0 : 0 < Θ := by positivity
  have htail : ‖∑ n ∈ Ioc a N, ((Λ n : ℂ) - 1)‖ ≤ 2 ^ (k + 1) * C₁ * x / L ^ A := by
    rw [← Ico_add_one_add_one_eq_Ioc]
    have hcongr : ∑ n ∈ Ico (a + 1) (N + 1), ((Λ n : ℂ) - 1)
        = ∑ n ∈ Ico (a + 1) (N + 1), vmSubLog k n * ((logInvPow k n : ℝ) : ℂ) := by
      refine sum_congr rfl fun n hn ↦ ?_
      have hn2 : 2 ≤ n := by have := (mem_Ico.1 hn).1; omega
      have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hl : Real.log n ≠ 0 := (Real.log_pos (by linarith)).ne'
      rw [vmSubLog, logInvPow, mul_assoc]
      push_cast
      rw [mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast hl)), mul_one]
    rw [hcongr]
    have hB : ∀ m, a + 1 ≤ m → m ≤ N + 1 →
        ‖∑ n ∈ Ico (a + 1) m, vmSubLog k n‖ ≤ 2 * C₁ * x * Θ := by
      intro m ham hmN
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Ico_add_one_add_one_eq_Ioc]
      have he : ∑ n ∈ Ioc a m', vmSubLog k n
          = ∑ n ∈ Ioc 0 m', vmSubLog k n - ∑ n ∈ Ioc 0 a, vmSubLog k n := by
        rw [← sum_Ioc_consecutive _ (Nat.zero_le a) (show a ≤ m' by omega)]; ring
      rw [he]
      have hm'x : (m' : ℝ) ≤ x := (Nat.cast_le.2 (show m' ≤ N by omega)).trans hNx
      have h1 := hpart x hx m' hm'x
      have h2 := hpart x hx a (hax.trans hsxx)
      refine (norm_sub_le _ _).trans ?_
      linarith
    have habel := norm_sum_mul_le_abel' (vmSubLog k) (fun n ↦ ((logInvPow k n : ℝ) : ℂ))
      (2 * C₁ * x * Θ) (a + 1) (N + 1) (by omega) hB
    refine habel.trans ?_
    -- the variation of the weight
    have hvar : ‖((logInvPow k (N + 1) : ℝ) : ℂ)‖ + ∑ n ∈ Ico (a + 1) (N + 1),
        ‖((logInvPow k (n + 1) : ℝ) : ℂ) - ((logInvPow k n : ℝ) : ℂ)‖ = logInvPow k (a + 1) := by
      have h1 : ∀ n ∈ Ico (a + 1) (N + 1),
          ‖((logInvPow k (n + 1) : ℝ) : ℂ) - ((logInvPow k n : ℝ) : ℂ)‖
            = -(logInvPow k (n + 1) - logInvPow k n) := by
        intro n hn
        have hn2 : 2 ≤ n := by have := (mem_Ico.1 hn).1; omega
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by linarith [logInvPow_antitone k hn2])]
      rw [sum_congr rfl h1, sum_neg_distrib,
        sum_Ico_sub (fun n ↦ logInvPow k n) (show a + 1 ≤ N + 1 by omega), Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (logInvPow_nonneg _ _)]
      ring
    rw [hvar]
    -- `(log (a + 1))^{-k} ≤ 2^k L^{-k}`
    have hga : logInvPow k (a + 1) ≤ 2 ^ k / L ^ k := by
      have hlt : √x < ((a + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
      have hl : L / 2 ≤ Real.log ((a + 1 : ℕ) : ℝ) := by
        have := Real.log_le_log (by linarith) hlt.le
        rwa [Real.log_sqrt hx0.le] at this
      rw [logInvPow, ← one_div, div_le_div_iff₀ (pow_pos (by linarith) _) (pow_pos hL0 _), one_mul]
      calc L ^ k = 2 ^ k * (L / 2) ^ k := by rw [← mul_pow]; congr 1; ring
        _ ≤ 2 ^ k * Real.log ((a + 1 : ℕ) : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hl k) (by positivity)
    -- `Θ L^A ≤ L^k`
    have hΘL : Θ * L ^ A ≤ L ^ k := by
      have e1 : Θ = L ^ ((15 / 16 : ℝ) * (k + 1)) := by
        rw [hΘ, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; push_cast; ring_nf
      rw [e1, ← Real.rpow_add hL0, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hLk : 0 < L ^ k := pow_pos hL0 k
    calc 2 * C₁ * x * Θ * logInvPow k (a + 1) ≤ 2 * C₁ * x * Θ * (2 ^ k / L ^ k) :=
          mul_le_mul_of_nonneg_left hga (by positivity)
      _ = 2 ^ (k + 1) * C₁ * x * (Θ / L ^ k) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (k + 1) * C₁ * x * (1 / L ^ A) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ hLk hLA, one_mul]; exact hΘL
      _ = 2 ^ (k + 1) * C₁ * x / L ^ A := by ring
  calc _ ≤ K * x / L ^ A + 2 ^ (k + 1) * C₁ * x / L ^ A := add_le_add hhead htail
    _ = (K + 2 ^ (k + 1) * C₁) * x / L ^ A := by ring

/-- **The prime number theorem with error term `x / (log x)^A`.** -/
theorem pnt : PNTStatement := by
  intro A hA
  obtain ⟨C, hC, h⟩ := exists_norm_sum_vmSub_le hA
  obtain ⟨K₂, hK₂, hp⟩ := exists_polylog_le_rpow (B := A) (δ := 1) hA one_pos
  refine ⟨C + K₂ + 2, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x with hL
  have hL0 : 0 < L := Real.log_pos (by linarith)
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
  set N : ℕ := ⌊x⌋₊ with hN
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hpsi : Chebyshev.psi x = ∑ n ∈ Ioc 0 N, Λ n := rfl
  rcases le_or_gt (Real.exp 1) x with hxe | hxe
  · have h1 := h x hxe
    have e : ∑ n ∈ Ioc 0 N, ((Λ n : ℂ) - 1) = ((Chebyshev.psi x - N : ℝ) : ℂ) := by
      rw [hpsi, sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : |(N : ℝ) - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h3 : 1 ≤ K₂ * x / L ^ A := by
      have := hp x (by linarith)
      rw [Real.rpow_one] at this
      rw [le_div_iff₀ hLA, one_mul]
      exact (Real.rpow_le_rpow hL0.le (by linarith) hA.le).trans this
    have h4 : 0 ≤ x / L ^ A := by positivity
    calc |Chebyshev.psi x - x| = |(Chebyshev.psi x - N) + (N - x)| := by ring_nf
      _ ≤ |Chebyshev.psi x - N| + |(N : ℝ) - x| := abs_add_le _ _
      _ ≤ C * x / L ^ A + K₂ * x / L ^ A := by linarith
      _ ≤ (C + K₂ + 2) * x / L ^ A := by
          rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]; nlinarith
  · have hL1 : L < 1 := by
      rw [hL, ← Real.log_exp 1]; exact Real.log_lt_log hx0 hxe
    have hLA1 : L ^ A ≤ 1 := Real.rpow_le_one hL0.le hL1.le hA.le
    have hpsi0 : 0 ≤ Chebyshev.psi x :=
      sum_nonneg fun n _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    have hpsix : Chebyshev.psi x ≤ x := by
      rw [hpsi]
      have : ∀ n ∈ Ioc 0 N, Λ n ≤ 1 := by
        intro n hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Ioc.1 hn).1
        have hnx : (n : ℝ) ≤ x := (Nat.cast_le.2 (mem_Ioc.1 hn).2).trans hNx
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          ((Real.log_le_log (by linarith) hnx).trans hL1.le)
      refine (sum_le_sum this).trans ?_
      rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one]; exact hNx
    have h1 : x ≤ x / L ^ A := by rw [le_div_iff₀ hLA]; nlinarith
    have h2 : |Chebyshev.psi x - x| ≤ 2 * x := by rw [abs_le]; constructor <;> linarith
    have h4 : 0 ≤ x / L ^ A := by positivity
    calc |Chebyshev.psi x - x| ≤ 2 * (x / L ^ A) := by linarith
      _ ≤ (C + K₂ + 2) * (x / L ^ A) := by nlinarith
      _ = (C + K₂ + 2) * x / L ^ A := by ring

end ThreePrimes
