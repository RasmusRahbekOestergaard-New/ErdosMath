/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# The Dirichlet series of Lemma 5.1 (blueprint, stage 4)

For `c, d ≥ 1` the blueprint's series is
`Z_{c,d}(s) = ∑_{m ∣ c^∞} ∑_{(n, cd) = 1} (n/φ(n)) (mn)^{-s}`.
Its coefficient at `n` depends only on the primes of `n`: a prime `p ∣ c` contributes `1`, a prime
`p ∣ d` with `p ∤ c` kills the term, and any other prime contributes `p/(p-1)`. So the coefficient
is `zCoef c d = ∏_{p ∣ n} g(p)`, a multiplicative function.

With `e_p(s) = 1 + p^{-s}/(p-1)` (this is the blueprint's `1 + p^{-1-s}/(1-p^{-1})`):

* `zSeries_hasSum`: for `Re s > 1`, `∑ zCoef c d n n^{-s} = ζ(s) P(s) ν_c(s) δ_d(s)`, where
  `P(s) = ∏_p e_p(s)`, `ν_c(s) = ∏_{p ∣ c} e_p(s)⁻¹` and
  `δ_d(s) = ∏_{p ∣ d, p ∤ c} (1 - p^{-s}) e_p(s)⁻¹`.
* `differentiableOn_eProd`: `P` is holomorphic on `Re s > 0`, so `zCont c d = ζ P ν_c δ_d` is
  holomorphic on `Re s > 0` except at `s = 1` (`differentiableAt_zCont`).
* `tendsto_zCont_residue`: `(s - 1) zCont c d s → P(1) ν_c(1) δ_d(1)` as `s → 1`.
* `eProd_one`: `P(1) = ∏_p (1 + 1/(p(p-1))) = ζ(2)ζ(3)/ζ(6)`.
* Bounds on `Re s ≥ ε`: `norm_eProd_le` (`|P(s)| ≤ C_ε`), `norm_nuFac_le` (`|ν_c(s)| ≤ C_ε c^ε`)
  and `norm_deltaFac_le` (`|δ_d(s)| ≤ C_ε d^ε`).
-/

open Finset Complex Filter Topology

namespace Young.Hybrid

/-! ### `B^{ω(n)} ≪_ε n^ε` -/

/-- For `B ≥ 1` and `ε > 0`, `B^{ω(n)} ≤ K n^ε` for all `n ≠ 0`. -/
theorem pow_card_primeFactors_le {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, n ≠ 0 → B ^ n.primeFactors.card ≤ K * (n : ℝ) ^ ε := by
  set N : ℕ := ⌈B ^ (1 / ε)⌉₊
  refine ⟨B ^ N, by positivity, fun n hn ↦ ?_⟩
  have hsplit := (card_filter_add_card_filter_not (s := n.primeFactors) (· < N)).symm
  rw [hsplit, pow_add]
  have h1 : B ^ (n.primeFactors.filter (· < N)).card ≤ B ^ N := by
    refine pow_le_pow_right₀ hB ?_
    calc (n.primeFactors.filter (· < N)).card ≤ (range N).card :=
          card_le_card fun p hp ↦ mem_range.2 (mem_filter.1 hp).2
      _ = N := card_range N
  have h2 : B ^ (n.primeFactors.filter (¬ · < N)).card ≤ (n : ℝ) ^ ε := by
    rw [← prod_const]
    calc ∏ _p ∈ n.primeFactors.filter (¬ · < N), B
        ≤ ∏ p ∈ n.primeFactors.filter (¬ · < N), (p : ℝ) ^ ε := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun p hp ↦ ?_
          have hpN : (N : ℝ) ≤ p := by exact_mod_cast not_lt.1 (mem_filter.1 hp).2
          have hBN : B ^ (1 / ε) ≤ p := (Nat.le_ceil _).trans hpN
          calc B = (B ^ (1 / ε)) ^ ε := by
                rw [← Real.rpow_mul (by linarith), one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one]
            _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hBN hε.le
      _ = (∏ p ∈ n.primeFactors.filter (¬ · < N), (p : ℝ)) ^ ε :=
          Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity) ε
      _ ≤ (n : ℝ) ^ ε := by
          refine Real.rpow_le_rpow (by positivity) ?_ hε.le
          have hdvd : ∏ p ∈ n.primeFactors.filter (¬ · < N), p ∣ n :=
            (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
          rw [← Nat.cast_prod]
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  calc B ^ (n.primeFactors.filter (· < N)).card * B ^ (n.primeFactors.filter (¬ · < N)).card
      ≤ B ^ N * (n : ℝ) ^ ε :=
        mul_le_mul h1 h2 (by positivity) (by positivity)

/-! ### The local factor `e_p(s)` -/

/-- `e_p(s) = 1 + p^{-s}/(p-1)`. -/
noncomputable def eFac (p : ℕ) (s : ℂ) : ℂ := 1 + (p : ℂ) ^ (-s) / ((p : ℂ) - 1)

theorem norm_natCast_sub_one {p : ℕ} (hp : p.Prime) : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rw [show (p : ℂ) - 1 = ((p - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

theorem norm_eFac_sub_one {p : ℕ} (hp : p.Prime) (s : ℂ) :
    ‖eFac p s - 1‖ = (p : ℝ) ^ (-s.re) / ((p : ℝ) - 1) := by
  rw [eFac, add_sub_cancel_left, norm_div, norm_natCast_sub_one hp,
    norm_natCast_cpow_of_pos hp.pos, neg_re]

theorem norm_eFac_sub_one_le {p : ℕ} (hp : p.Prime) {s : ℂ} {ε : ℝ} (hs : ε ≤ s.re) :
    ‖eFac p s - 1‖ ≤ 2 * (p : ℝ) ^ (-1 - ε) := by
  rw [norm_eFac_sub_one hp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  rw [div_le_iff₀ (by linarith)]
  have h1 : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : (p : ℝ) ^ (-1 - ε) * p = (p : ℝ) ^ (-ε) := by
    rw [show -1 - ε = -ε - 1 by ring, Real.rpow_sub_one hp0.ne', div_mul_cancel₀ _ hp0.ne']
  have h3 : 0 ≤ (p : ℝ) ^ (-1 - ε) := by positivity
  nlinarith

/-- On `Re s ≥ ε > 0` every local factor stays away from `0`: `|e_p(s)| ≥ 1 - 2^{-ε}`. -/
theorem one_sub_le_norm_eFac {p : ℕ} (hp : p.Prime) {s : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hs : ε ≤ s.re) : 1 - (2 : ℝ) ^ (-ε) ≤ ‖eFac p s‖ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsub : ‖eFac p s - 1‖ ≤ (2 : ℝ) ^ (-ε) := by
    rw [norm_eFac_sub_one hp]
    calc (p : ℝ) ^ (-s.re) / ((p : ℝ) - 1) ≤ (p : ℝ) ^ (-s.re) :=
          div_le_self (by positivity) (by linarith)
      _ ≤ (p : ℝ) ^ (-ε) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (2 : ℝ) ^ (-ε) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
  have := norm_sub_norm_le (1 : ℂ) (1 - eFac p s)
  rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
  linarith

theorem two_rpow_neg_lt_one {ε : ℝ} (hε : 0 < ε) : (2 : ℝ) ^ (-ε) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem eFac_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : eFac p s ≠ 0 := by
  intro h
  have := one_sub_le_norm_eFac hp hs le_rfl
  rw [h, norm_zero] at this
  linarith [two_rpow_neg_lt_one hs]

theorem norm_inv_eFac_le {p : ℕ} (hp : p.Prime) {s : ℂ} {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ s.re) :
    ‖(eFac p s)⁻¹‖ ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ (by linarith [two_rpow_neg_lt_one hε]) (one_sub_le_norm_eFac hp hε hs)

theorem differentiable_natCast_cpow_neg {p : ℕ} (hp : p ≠ 0) :
    Differentiable ℂ fun s : ℂ ↦ (p : ℂ) ^ (-s) :=
  differentiable_neg.const_cpow (Or.inl (by exact_mod_cast hp))

theorem differentiable_eFac {p : ℕ} (hp : p ≠ 0) : Differentiable ℂ (eFac p) :=
  ((differentiable_natCast_cpow_neg hp).div_const _).const_add 1

/-! ### The Euler product `P(s) = ∏_p e_p(s)` -/

/-- `P(s) = ∏_p e_p(s)`. -/
noncomputable def eProd (s : ℂ) : ℂ := ∏' p : Nat.Primes, eFac p s

theorem summable_primes_rpow {ε : ℝ} (hε : 0 < ε) :
    Summable fun p : Nat.Primes ↦ 2 * ((p : ℕ) : ℝ) ^ (-1 - ε) :=
  (Nat.Primes.summable_rpow.2 (by linarith)).mul_left 2

theorem continuous_eFac_sub_one (p : Nat.Primes) :
    Continuous fun s : ℂ ↦ ((p : ℕ) : ℂ) ^ (-s) / (((p : ℕ) : ℂ) - 1) := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  exact (continuous_neg.const_cpow (Or.inl hp0)).div_const _

theorem hasProdLocallyUniformlyOn_eFac {ε : ℝ} (hε : 0 < ε) :
    HasProdLocallyUniformlyOn (fun (p : Nat.Primes) (s : ℂ) ↦ eFac p s) eProd
      {s : ℂ | ε < s.re} := by
  have hopen : IsOpen {s : ℂ | ε < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have := Summable.hasProdLocallyUniformlyOn_one_add (f := fun (p : Nat.Primes) (s : ℂ) ↦
      ((p : ℕ) : ℂ) ^ (-s) / (((p : ℕ) : ℂ) - 1)) hopen (summable_primes_rpow hε)
    (Eventually.of_forall fun p s hs ↦ by
      have := norm_eFac_sub_one_le p.2 (le_of_lt (show ε < s.re from hs))
      rwa [eFac, add_sub_cancel_left] at this)
    (fun p ↦ (continuous_eFac_sub_one p).continuousOn)
  exact this

theorem multipliable_eFac {s : ℂ} (hs : 0 < s.re) :
    Multipliable fun p : Nat.Primes ↦ eFac p s :=
  ((hasProdLocallyUniformlyOn_eFac (ε := s.re / 2) (by linarith)).hasProd
    (show s.re / 2 < s.re by linarith)).multipliable

theorem hasProd_eFac {s : ℂ} (hs : 0 < s.re) :
    HasProd (fun p : Nat.Primes ↦ eFac p s) (eProd s) :=
  (multipliable_eFac hs).hasProd

/-- **`P` is holomorphic on `Re s > 0`.** -/
theorem differentiableOn_eProd : DifferentiableOn ℂ eProd {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  have hopen : IsOpen {z : ℂ | s.re / 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hD : DifferentiableOn ℂ eProd {z : ℂ | s.re / 2 < z.re} := by
    refine (hasProdLocallyUniformlyOn_eFac (ε := s.re / 2) (by linarith)).differentiableOn
      (Eventually.of_forall fun S ↦ ?_) hopen
    simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (u := S)
      (fun p _ ↦ (differentiable_eFac p.2.ne_zero).differentiableOn)
  exact (hD.differentiableAt (hopen.mem_nhds (by show s.re / 2 < s.re; linarith))).differentiableWithinAt

/-- `‖∏ (1 + f i)‖ ≤ exp (∑ ‖f i‖)` for an infinite product. -/
theorem norm_tprod_le_exp {ι : Type*} {f : ι → ℂ} {P : ℂ} (hP : HasProd (fun i ↦ 1 + f i) P)
    (hf : Summable fun i ↦ ‖f i‖) : ‖P‖ ≤ Real.exp (∑' i, ‖f i‖) := by
  have hfin : ∀ S : Finset ι, ‖∏ i ∈ S, (1 + f i)‖ ≤ Real.exp (∑' i, ‖f i‖) := fun S ↦ by
    calc ‖∏ i ∈ S, (1 + f i)‖ ≤ ∏ i ∈ S, ‖1 + f i‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ i ∈ S, Real.exp ‖f i‖ := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
          calc ‖1 + f i‖ ≤ ‖(1 : ℂ)‖ + ‖f i‖ := norm_add_le _ _
            _ = ‖f i‖ + 1 := by rw [norm_one, add_comm]
            _ ≤ Real.exp ‖f i‖ := Real.add_one_le_exp _
      _ = Real.exp (∑ i ∈ S, ‖f i‖) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' i, ‖f i‖) :=
          Real.exp_le_exp.2 (hf.sum_le_tsum S fun _ _ ↦ norm_nonneg _)
  exact le_of_tendsto' (continuous_norm.tendsto P |>.comp hP) hfin

/-- **`|P(s)| ≤ C_ε` on `Re s ≥ ε`.** -/
theorem norm_eProd_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ s : ℂ, ε ≤ s.re → ‖eProd s‖ ≤ C := by
  refine ⟨Real.exp (∑' p : Nat.Primes, 2 * ((p : ℕ) : ℝ) ^ (-1 - ε)), fun s hs ↦ ?_⟩
  have hs0 : 0 < s.re := by linarith
  have hb : ∀ p : Nat.Primes, ‖eFac p s - 1‖ ≤ 2 * ((p : ℕ) : ℝ) ^ (-1 - ε) :=
    fun p ↦ norm_eFac_sub_one_le p.2 hs
  have hsum : Summable fun p : Nat.Primes ↦ ‖eFac p s - 1‖ :=
    (summable_primes_rpow hε).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  have hP : HasProd (fun p : Nat.Primes ↦ 1 + (eFac p s - 1)) (eProd s) := by
    simpa using hasProd_eFac hs0
  refine (norm_tprod_le_exp hP hsum).trans (Real.exp_le_exp.2 ?_)
  exact hsum.tsum_le_tsum hb (summable_primes_rpow hε)

/-! ### The coefficients and the finite correction factors -/

/-- The value of the coefficient at the primes: `1` for `p ∣ c`, `0` for `p ∣ d`, `p ∤ c`, and
`p/(p-1)` otherwise. -/
noncomputable def zLoc (c d p : ℕ) : ℂ :=
  if p ∣ c then 1 else if p ∣ d then 0 else (p : ℂ) / ((p : ℂ) - 1)

/-- The coefficients of `Z_{c,d}`: `zCoef c d n = ∏_{p ∣ n} zLoc c d p`. -/
noncomputable def zCoef (c d : ℕ) : ArithmeticFunction ℂ :=
  ArithmeticFunction.prodPrimeFactors (zLoc c d)

/-- `ν_c(s) = ∏_{p ∣ c} e_p(s)⁻¹`. -/
noncomputable def nuFac (c : ℕ) (s : ℂ) : ℂ := ∏ p ∈ c.primeFactors, (eFac p s)⁻¹

/-- `δ_d^{(c)}(s) = ∏_{p ∣ d, p ∤ c} (1 - p^{-s}) e_p(s)⁻¹`. -/
noncomputable def deltaFac (c d : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ d.primeFactors with ¬ p ∣ c, (1 - (p : ℂ) ^ (-s)) * (eFac p s)⁻¹

/-- The continuation `ζ(s) P(s) ν_c(s) δ_d(s)` of `Z_{c,d}`. -/
noncomputable def zCont (c d : ℕ) (s : ℂ) : ℂ :=
  riemannZeta s * eProd s * nuFac c s * deltaFac c d s

theorem norm_zLoc_le {c d p : ℕ} (hp : p.Prime) : ‖zLoc c d p‖ ≤ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold zLoc
  split_ifs
  · simp
  · simp
  · rw [norm_div, norm_natCast_sub_one hp, Complex.norm_natCast, div_le_iff₀ (by linarith)]
    linarith

theorem norm_zCoef_le {c d n : ℕ} : ‖zCoef c d n‖ ≤ 2 ^ n.primeFactors.card := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zCoef]
  rw [zCoef, ArithmeticFunction.prodPrimeFactors_apply hn, norm_prod, ← prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦
    norm_zLoc_le (Nat.prime_of_mem_primeFactors hp)

theorem zCoef_prime_pow {c d p : ℕ} (hp : p.Prime) (e : ℕ) :
    zCoef c d (p ^ (e + 1)) = zLoc c d p := by
  rw [zCoef, ArithmeticFunction.prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_prime_pow (Nat.succ_ne_zero e) hp, prod_singleton]

/-- The summand `zCoef c d n n^{-s}`. -/
noncomputable def zTerm (c d : ℕ) (s : ℂ) (n : ℕ) : ℂ := zCoef c d n * (n : ℂ) ^ (-s)

theorem summable_norm_zTerm {c d : ℕ} {s : ℂ} (hs : 1 < s.re) :
    Summable fun n ↦ ‖zTerm c d s n‖ := by
  obtain ⟨K, hK, hKb⟩ := pow_card_primeFactors_le (B := 2) (ε := (s.re - 1) / 2) (by norm_num)
    (by linarith)
  have hsum : Summable fun n : ℕ ↦ K * (n : ℝ) ^ ((s.re - 1) / 2 - s.re) :=
    (Real.summable_nat_rpow.2 (by linarith)).mul_left K
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zTerm, zCoef]
    have : (0 : ℝ) ^ ((s.re - 1) / 2 - s.re) = 0 :=
      Real.zero_rpow (by linarith)
    rw [this, mul_zero]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [zTerm, norm_mul, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), neg_re]
  calc ‖zCoef c d n‖ * (n : ℝ) ^ (-s.re) ≤ K * (n : ℝ) ^ ((s.re - 1) / 2) * (n : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (norm_zCoef_le.trans (hKb n hn)) (by positivity)
    _ = K * (n : ℝ) ^ ((s.re - 1) / 2 - s.re) := by
        rw [sub_eq_add_neg _ s.re, Real.rpow_add hn0]; ring

theorem zTerm_mul {c d : ℕ} (s : ℂ) {m n : ℕ} (h : Nat.Coprime m n) :
    zTerm c d s (m * n) = zTerm c d s m * zTerm c d s n := by
  have hm : zCoef c d (m * n) = zCoef c d m * zCoef c d n :=
    (ArithmeticFunction.IsMultiplicative.prodPrimeFactors (zLoc c d)).map_mul_of_coprime h
  rw [zTerm, zTerm, zTerm, hm, Nat.cast_mul, natCast_mul_natCast_cpow]
  ring

theorem natCast_pow_cpow (p e : ℕ) (s : ℂ) : ((p ^ e : ℕ) : ℂ) ^ s = ((p : ℂ) ^ s) ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, Nat.cast_mul, natCast_mul_natCast_cpow, ih, pow_succ]

theorem norm_cpow_neg_lt_one {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_natCast_cpow_of_pos hp.pos, neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

/-- The Euler factor of `Z_{c,d}` at `p`: `1 + g(p) x/(1 - x)` with `x = p^{-s}`. -/
theorem tsum_zTerm_prime_pow {c d p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    ∑' e, zTerm c d s (p ^ e) =
      1 + zLoc c d p * ((p : ℂ) ^ (-s) / (1 - (p : ℂ) ^ (-s))) := by
  set x := (p : ℂ) ^ (-s)
  have hx : ‖x‖ < 1 := norm_cpow_neg_lt_one hp (by linarith)
  have hsum : Summable fun e ↦ zTerm c d s (p ^ e) :=
    ((summable_norm_zTerm hs).comp_injective (Nat.pow_right_injective hp.two_le)).of_norm
  rw [hsum.tsum_eq_zero_add]
  have h0 : zTerm c d s (p ^ 0) = 1 := by simp [zTerm, zCoef]
  have h1 : ∀ e, zTerm c d s (p ^ (e + 1)) = zLoc c d p * x * x ^ e := fun e ↦ by
    rw [zTerm, zCoef_prime_pow hp, natCast_pow_cpow, pow_succ]; ring
  simp_rw [h0, h1]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hx]
  ring

/-- The correction at `p`: `e_p⁻¹` for `p ∣ c`, `(1 - p^{-s}) e_p⁻¹` for `p ∣ d`, `p ∤ c`, and `1`
otherwise. -/
noncomputable def hLoc (c d p : ℕ) (s : ℂ) : ℂ :=
  if p ∣ c then (eFac p s)⁻¹ else if p ∣ d then (1 - (p : ℂ) ^ (-s)) * (eFac p s)⁻¹ else 1

/-- **Local identity**: the Euler factor of `Z_{c,d}` is `(1 - p^{-s})⁻¹ e_p(s) h_p(s)`. -/
theorem local_factor_eq {c d p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 + zLoc c d p * ((p : ℂ) ^ (-s) / (1 - (p : ℂ) ^ (-s))) =
      (1 - (p : ℂ) ^ (-s))⁻¹ * eFac p s * hLoc c d p s := by
  have he := eFac_ne_zero hp hs
  have hx : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
    intro h
    have := norm_cpow_neg_lt_one hp hs
    rw [show (p : ℂ) ^ (-s) = 1 by linear_combination -h, norm_one] at this
    exact lt_irrefl _ this
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hp.one_lt.ne'
  unfold zLoc hLoc
  split_ifs
  · field_simp; ring
  · field_simp; ring
  · unfold eFac at he ⊢
    field_simp
    ring

theorem hLoc_eq_one {c d p : ℕ} (hc : ¬ p ∣ c) (hd : ¬ p ∣ d) (s : ℂ) : hLoc c d p s = 1 := by
  simp [hLoc, hc, hd]

theorem prod_hLoc_eq {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0) (s : ℂ) :
    ∏ p ∈ (c * d).primeFactors, hLoc c d p s = nuFac c s * deltaFac c d s := by
  have hU : (c * d).primeFactors = c.primeFactors ∪ d.primeFactors.filter (¬ · ∣ c) := by
    ext p
    simp only [Nat.primeFactors_mul hc hd, mem_union, mem_filter, Nat.mem_primeFactors]
    tauto
  have hD : Disjoint c.primeFactors (d.primeFactors.filter (¬ · ∣ c)) := by
    rw [disjoint_left]
    intro p hp hp'
    exact (mem_filter.1 hp').2 (Nat.dvd_of_mem_primeFactors hp)
  rw [hU, prod_union hD, nuFac, deltaFac]
  congr 1
  · exact prod_congr rfl fun p hp ↦ by simp [hLoc, Nat.dvd_of_mem_primeFactors hp]
  · refine prod_congr rfl fun p hp ↦ ?_
    rw [mem_filter] at hp
    simp [hLoc, hp.2, Nat.dvd_of_mem_primeFactors hp.1]

theorem hasProd_hLoc {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0) (s : ℂ) :
    HasProd (fun p : Nat.Primes ↦ hLoc c d p s) (nuFac c s * deltaFac c d s) := by
  rw [← prod_hLoc_eq hc hd s]
  set S : Finset Nat.Primes := (c * d).primeFactors.subtype Nat.Prime
  have hS : ∏ p ∈ S, hLoc c d p s = ∏ p ∈ (c * d).primeFactors, hLoc c d p s := by
    have := Finset.prod_subtype_eq_prod_filter (s := (c * d).primeFactors)
      (fun n ↦ hLoc c d n s) (p := Nat.Prime)
    rw [filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primeFactors hp] at this
    exact this
  rw [← hS]
  refine hasProd_prod_of_ne_finset_one fun p hp ↦ hLoc_eq_one ?_ ?_ s
  · intro h
    exact hp (Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨p.2, dvd_mul_of_dvd_left h d,
      mul_ne_zero hc hd⟩))
  · intro h
    exact hp (Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨p.2, dvd_mul_of_dvd_right h c,
      mul_ne_zero hc hd⟩))

/-- **Lemma 5.1, the Euler product**: for `Re s > 1`,
`∑ zCoef c d n n^{-s} = ζ(s) P(s) ν_c(s) δ_d(s)`. -/
theorem zSeries_hasSum {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    HasSum (zTerm c d s) (zCont c d s) := by
  have hs0 : 0 < s.re := by linarith
  have hE := EulerProduct.eulerProduct_hasProd (f := zTerm c d s) (by simp [zTerm, zCoef])
    (fun h ↦ zTerm_mul s h) (summable_norm_zTerm hs) (by simp [zTerm])
  have hR : HasProd (fun p : Nat.Primes ↦ ∑' e, zTerm c d s ((p : ℕ) ^ e)) (zCont c d s) := by
    have h3 := ((riemannZeta_eulerProduct_hasProd hs).mul (hasProd_eFac hs0)).mul
      (hasProd_hLoc hc hd s)
    rw [zCont, mul_assoc _ (nuFac c s)]
    convert h3 using 1
    ext p
    rw [tsum_zTerm_prime_pow p.2 hs, local_factor_eq p.2 hs0]
  rw [← hE.unique hR]
  exact (summable_norm_zTerm hs).of_norm.hasSum

/-! ### Holomorphy and the residue at `s = 1` -/

theorem differentiableAt_nuFac (c : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (nuFac c) s := by
  unfold nuFac
  have : (fun z ↦ ∏ p ∈ c.primeFactors, (eFac p z)⁻¹) = ∏ p ∈ c.primeFactors, fun z ↦ (eFac p z)⁻¹ := by
    ext z; simp [Finset.prod_apply]
  rw [this]
  refine DifferentiableAt.finsetProd fun p hp ↦ ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  exact ((differentiable_eFac hp'.ne_zero) s).inv (eFac_ne_zero hp' hs)

theorem differentiableAt_deltaFac (c d : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (deltaFac c d) s := by
  unfold deltaFac
  have : (fun z ↦ ∏ p ∈ d.primeFactors with ¬ p ∣ c, (1 - (p : ℂ) ^ (-z)) * (eFac p z)⁻¹) =
      ∏ p ∈ d.primeFactors with ¬ p ∣ c, fun z ↦ (1 - (p : ℂ) ^ (-z)) * (eFac p z)⁻¹ := by
    ext z; simp [Finset.prod_apply]
  rw [this]
  refine DifferentiableAt.finsetProd fun p hp ↦ ?_
  have hp' := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
  exact (((differentiable_natCast_cpow_neg hp'.ne_zero) s).const_sub 1).mul
    (((differentiable_eFac hp'.ne_zero) s).inv (eFac_ne_zero hp' hs))

theorem differentiableAt_eProd {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ eProd s :=
  differentiableOn_eProd.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)

/-- **`zCont c d` is holomorphic on `Re s > 0`, `s ≠ 1`.** -/
theorem differentiableAt_zCont (c d : ℕ) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    DifferentiableAt ℂ (zCont c d) s :=
  (((differentiableAt_riemannZeta h1).mul (differentiableAt_eProd hs)).mul
    (differentiableAt_nuFac c hs)).mul (differentiableAt_deltaFac c d hs)

/-- **The residue at `s = 1`**: `(s - 1) zCont c d s → P(1) ν_c(1) δ_d(1)`. -/
theorem tendsto_zCont_residue (c d : ℕ) :
    Tendsto (fun s ↦ (s - 1) * zCont c d s) (𝓝[≠] 1)
      (𝓝 (eProd 1 * nuFac c 1 * deltaFac c d 1)) := by
  have h1 : (0 : ℝ) < (1 : ℂ).re := by simp
  have hc : ContinuousAt (fun s ↦ eProd s * nuFac c s * deltaFac c d s) 1 :=
    (((differentiableAt_eProd h1).mul (differentiableAt_nuFac c h1)).mul
      (differentiableAt_deltaFac c d h1)).continuousAt
  have := riemannZeta_residue_one.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)
  rw [one_mul] at this
  refine this.congr fun s ↦ ?_
  simp only [zCont]
  ring

/-! ### The residue constant `P(1) = ζ(2)ζ(3)/ζ(6)` -/

theorem eFac_one {p : ℕ} (_hp : p.Prime) : eFac p 1 = 1 + 1 / ((p : ℂ) * ((p : ℂ) - 1)) := by
  rw [eFac, cpow_neg_one]
  field_simp

theorem natCast_cpow_neg_ofNat (p k : ℕ) : (p : ℂ) ^ (-(k : ℂ)) = ((p : ℂ) ^ k)⁻¹ := by
  rw [cpow_neg, cpow_natCast]

/-- **`P(1) = ∏_p (1 + 1/(p(p-1))) = ζ(2)ζ(3)/ζ(6)`.** -/
theorem eProd_one : eProd 1 = riemannZeta 2 * riemannZeta 3 / riemannZeta 6 := by
  have h6 : riemannZeta 6 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  rw [eq_div_iff h6]
  have hA := (riemannZeta_eulerProduct_hasProd (s := 6) (by norm_num)).mul
    (hasProd_eFac (s := 1) (by norm_num))
  have hB := (riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)).mul
    (riemannZeta_eulerProduct_hasProd (s := 3) (by norm_num))
  rw [mul_comm (eProd 1)]
  refine hA.unique ?_
  convert hB using 1
  ext p
  have hp := p.2
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : ((p : ℕ) : ℂ) - 1 ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hp.one_lt.ne'
  have hp1' : ((p : ℕ) : ℂ) + 1 ≠ 0 := by
    have : (0 : ℝ) < (p : ℕ) + 1 := by positivity
    exact_mod_cast this.ne'
  have hq : ((p : ℕ) : ℂ) ^ 2 - (p : ℕ) + 1 ≠ 0 := by
    have : (0 : ℝ) < ((p : ℕ) : ℝ) ^ 2 - (p : ℕ) + 1 := by nlinarith
    exact_mod_cast this.ne'
  rw [eFac_one hp,
    show (6 : ℂ) = ((6 : ℕ) : ℂ) by norm_num, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
    show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
    natCast_cpow_neg_ofNat, natCast_cpow_neg_ofNat, natCast_cpow_neg_ofNat]
  set P : ℂ := ((p : ℕ) : ℂ)
  have hgt : ∀ k : ℕ, k ≠ 0 → P ^ k - 1 ≠ 0 := fun k hk ↦ by
    have : (1 : ℝ) < ((p : ℕ) : ℝ) ^ k := one_lt_pow₀ (by exact_mod_cast hp.one_lt) hk
    rw [sub_ne_zero]
    simp only [P]
    exact_mod_cast this.ne'
  have key : ∀ k : ℕ, k ≠ 0 → (1 - (P ^ k)⁻¹)⁻¹ = P ^ k / (P ^ k - 1) := fun k hk ↦ by
    have := hgt k hk
    have h0 : P ^ k ≠ 0 := pow_ne_zero _ hp0
    field_simp
  rw [key 6 (by norm_num), key 2 (by norm_num), key 3 (by norm_num)]
  have h6' := hgt 6 (by norm_num)
  have h2' := hgt 2 (by norm_num)
  have h3' := hgt 3 (by norm_num)
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h2' h3')]
  field_simp
  ring

/-! ### Bounds for the correction factors on `Re s ≥ ε` -/

/-- **`|ν_c(s)| ≤ K c^ε`** on `Re s ≥ ε`. -/
theorem norm_nuFac_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ c : ℕ, c ≠ 0 → ∀ s : ℂ, ε ≤ s.re → ‖nuFac c s‖ ≤ K * (c : ℝ) ^ ε := by
  have hB : 1 ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
    have h1 := two_rpow_neg_lt_one hε
    have h0 : 0 < (2 : ℝ) ^ (-ε) := by positivity
    rw [one_le_inv₀ (by linarith)]; linarith
  obtain ⟨K, hK, hKb⟩ := pow_card_primeFactors_le hB hε
  refine ⟨K, hK, fun c hc s hs ↦ ?_⟩
  refine le_trans ?_ (hKb c hc)
  rw [nuFac, ← prod_const]
  exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦
    norm_inv_eFac_le (Nat.prime_of_mem_primeFactors hp) hε hs)

/-- **`|δ_d^{(c)}(s)| ≤ K d^ε`** on `Re s ≥ ε`. -/
theorem norm_deltaFac_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ c d : ℕ, d ≠ 0 → ∀ s : ℂ, ε ≤ s.re →
      ‖deltaFac c d s‖ ≤ K * (d : ℝ) ^ ε := by
  have h1 := two_rpow_neg_lt_one hε
  have h0 : 0 < (2 : ℝ) ^ (-ε) := by positivity
  have hB : 1 ≤ 2 * (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
    have : 1 ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ := by rw [one_le_inv₀ (by linarith)]; linarith
    linarith
  obtain ⟨K, hK, hKb⟩ := pow_card_primeFactors_le hB hε
  refine ⟨K, hK, fun c d hd s hs ↦ ?_⟩
  refine le_trans ?_ (hKb d hd)
  rw [deltaFac]
  refine (Finset.norm_prod_le _ _).trans ?_
  calc ∏ p ∈ d.primeFactors with ¬ p ∣ c, ‖(1 - (p : ℂ) ^ (-s)) * (eFac p s)⁻¹‖
      ≤ ∏ p ∈ d.primeFactors with ¬ p ∣ c, 2 * (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
        have hp' := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
        rw [norm_mul]
        refine mul_le_mul ?_ (norm_inv_eFac_le hp' hε hs) (norm_nonneg _) (by norm_num)
        calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
          _ ≤ 2 := by
              rw [norm_one]; linarith [norm_cpow_neg_lt_one hp' (show 0 < s.re by linarith)]
    _ = (2 * (1 - (2 : ℝ) ^ (-ε))⁻¹) ^ (d.primeFactors.filter (¬ · ∣ c)).card := prod_const _
    _ ≤ (2 * (1 - (2 : ℝ) ^ (-ε))⁻¹) ^ d.primeFactors.card :=
        pow_le_pow_right₀ hB (card_le_card (filter_subset _ _))

/-! ### `ζ` on the strip `Re s > 0`: `ζ(s) = 1/(s-1) + 1 - s ∫_1^∞ {t} t^{-s-1} dt` -/

open MeasureTheory Set

/-- `{t}` for `t > 1`, and `0` otherwise. -/
noncomputable def fractTail (t : ℝ) : ℂ := (Ioi (1 : ℝ)).indicator (fun t ↦ ((Int.fract t : ℝ) : ℂ)) t

/-- `G(s) = ∫_1^∞ {t} t^{-s-1} dt`, as a Mellin transform. -/
noncomputable def zetaTail (s : ℂ) : ℂ := mellin fractTail (-s)

theorem measurable_fractTail : Measurable fractTail :=
  (Complex.measurable_ofReal.comp measurable_fract).indicator measurableSet_Ioi

theorem norm_fractTail_le (t : ℝ) : ‖fractTail t‖ ≤ 1 := by
  unfold fractTail
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · rw [indicator_of_mem ht, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  · rw [indicator_of_notMem ht, norm_zero]; norm_num

theorem zetaTail_eq (s : ℂ) :
    zetaTail s = ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [zetaTail, mellin]
  have : (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) • fractTail t) =
      (Ioi (1 : ℝ)).indicator (fun t ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    ext t
    unfold fractTail
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul, mul_comm, neg_add']
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]
  rw [this, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right zero_le_one]

theorem integrableOn_fract_cpow {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  have hI : IntegrableOn (fun t : ℝ ↦ t ^ (-s.re - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  refine hI.mono' ?_ ?_
  · refine (Measurable.mul (Complex.measurable_ofReal.comp measurable_fract) ?_).aestronglyMeasurable
    exact (Complex.measurable_ofReal.pow_const _)
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg t),
      norm_cpow_eq_rpow_re_of_pos ht0]
    have : (-(s + 1)).re = -s.re - 1 := by simp; ring
    rw [this]
    calc Int.fract t * t ^ (-s.re - 1) ≤ 1 * t ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (Int.fract_lt_one t).le (by positivity)
      _ = t ^ (-s.re - 1) := one_mul _

/-- **`|G(s)| ≤ 1/Re s`.** -/
theorem norm_zetaTail_le {s : ℂ} (hs : 0 < s.re) : ‖zetaTail s‖ ≤ 1 / s.re := by
  rw [zetaTail_eq]
  have hI : IntegrableOn (fun t : ℝ ↦ t ^ (-s.re - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have hval : ∫ t in Ioi (1 : ℝ), t ^ (-s.re - 1) = 1 / s.re := by
    rw [integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
      show -s.re - 1 + 1 = -s.re by ring, neg_div_neg_eq]
  rw [← hval]
  refine norm_integral_le_of_norm_le hI (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg t),
    norm_cpow_eq_rpow_re_of_pos ht0]
  have : (-(s + 1)).re = -s.re - 1 := by simp; ring
  rw [this]
  calc Int.fract t * t ^ (-s.re - 1) ≤ 1 * t ^ (-s.re - 1) :=
        mul_le_mul_of_nonneg_right (Int.fract_lt_one t).le (by positivity)
    _ = t ^ (-s.re - 1) := one_mul _

/-- **`G` is holomorphic on `Re s > 0`.** -/
theorem differentiableAt_zetaTail {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ zetaTail s := by
  have hloc : LocallyIntegrable fractTail := fun x ↦ ⟨Ioo (x - 1) (x + 1),
    Ioo_mem_nhds (by linarith) (by linarith),
    IntegrableOn.of_bound (by simp) measurable_fractTail.aestronglyMeasurable 1
      (Eventually.of_forall norm_fractTail_le)⟩
  have hM : DifferentiableAt ℂ (mellin fractTail) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1)
      (hloc.locallyIntegrableOn _) ?_ (by simp; linarith) ?_ (by simp)
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
      exact norm_fractTail_le t
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      have : fractTail t = 0 := by
        unfold fractTail
        exact indicator_of_notMem (fun h ↦ absurd (Set.mem_Ioi.1 h) (not_lt.2 ht.2.le)) _
      rw [this, norm_zero]
      positivity
  exact hM.comp s differentiableAt_id.neg

/-- For `Re s > 1`: `ζ(s) = s/(s-1) - s G(s)`. -/
theorem riemannZeta_eq_zetaTail_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * zetaTail s := by
  have hs0 : 0 < s.re := by linarith
  have hO : (fun n ↦ ∑ k ∈ Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    simp
  rw [← LSeries_one_eq_riemannZeta hs,
    LSeries_eq_mul_integral _ zero_le_one hs (LSeriesSummable_one_iff.2 hs) hO]
  have hfl : ∀ t ∈ Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s + 1)) =
      (t : ℂ) ^ (-s) - ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    simp only [Pi.one_apply, sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
    have hfloor : ((⌊t⌋₊ : ℕ) : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
      rw [Int.fract, ← Int.natCast_floor_eq_floor ht0.le]
      push_cast
      ring
    rw [hfloor, sub_mul]
    congr 1
    rw [show -s = 1 + (-(s + 1)) by ring, cpow_add _ _ htc, cpow_one]
  rw [setIntegral_congr_fun measurableSet_Ioi hfl, integral_sub, integral_Ioi_cpow_of_lt
    (by simp; linarith) one_pos, ← zetaTail_eq]
  · have hs1 : s - 1 ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [h] at hs; simp at hs
    have hs1' : 1 - s ≠ 0 := fun h ↦ hs1 (by linear_combination -h)
    rw [Complex.ofReal_one, one_cpow]
    rw [show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg, mul_sub, mul_one_div]
  · exact integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos
  · exact integrableOn_fract_cpow hs0

/-- **`ζ(s) = 1/(s-1) + 1 - s G(s)` on `Re s > 0`, `s ≠ 1`.** -/
theorem riemannZeta_eq_zetaTail {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = (s - 1)⁻¹ + 1 - s * zetaTail s := by
  set U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ riemannZeta₀ U :=
    differentiable_riemannZeta₀.differentiableOn.analyticOnNhd hU
  have hB : AnalyticOnNhd ℂ (fun z ↦ 1 - z * zetaTail z) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU
    exact ((differentiableAt_id.mul (differentiableAt_zetaTail hz)).const_sub 1).differentiableWithinAt
  have hev : riemannZeta₀ =ᶠ[𝓝 2] fun z ↦ 1 - z * zetaTail z := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hV] with z hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.2 hz1
    rw [← sub_eq_iff_eq_add'.2 (riemannZeta_eq_inv_sub_add hz1),
      riemannZeta_eq_zetaTail_of_one_lt hz]
    field_simp
    ring
  have hEq := hA.eqOn_of_preconnected_of_eventuallyEq hB (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ U by simp [U]) hev hs
  rw [riemannZeta_eq_inv_sub_add h1, hEq]
  ring

/-- **The bound for `ζ` on the strip**: for `Re s ≥ ε > 0`, `s ≠ 1`,
`|ζ(s)| ≤ 1/|s - 1| + 1 + |s|/ε`. -/
theorem norm_riemannZeta_le {ε : ℝ} (hε : 0 < ε) {s : ℂ} (hs : ε ≤ s.re) (h1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ ‖s - 1‖⁻¹ + 1 + ‖s‖ / ε := by
  rw [riemannZeta_eq_zetaTail (by linarith) h1]
  have hG := norm_zetaTail_le (show 0 < s.re by linarith)
  calc ‖(s - 1)⁻¹ + 1 - s * zetaTail s‖ ≤ ‖(s - 1)⁻¹‖ + ‖(1 : ℂ)‖ + ‖s * zetaTail s‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ ‖s - 1‖⁻¹ + 1 + ‖s‖ / ε := by
        rw [norm_inv, norm_one, norm_mul]
        gcongr
        calc ‖s‖ * ‖zetaTail s‖ ≤ ‖s‖ * (1 / s.re) := by gcongr
          _ ≤ ‖s‖ * (1 / ε) := by gcongr
          _ = ‖s‖ / ε := by ring

/-- **Lemma 5.1, the bound**: for `Re s ≥ ε > 0` and `s ≠ 1`,
`|zCont c d s| ≤ K (1/|s - 1| + 1 + |s|) c^ε d^ε`. -/
theorem norm_zCont_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ c d : ℕ, c ≠ 0 → d ≠ 0 → ∀ s : ℂ, ε ≤ s.re → s ≠ 1 →
      ‖zCont c d s‖ ≤ K * (‖s - 1‖⁻¹ + 1 + ‖s‖) * (c : ℝ) ^ ε * (d : ℝ) ^ ε := by
  obtain ⟨C, hC⟩ := norm_eProd_le hε
  obtain ⟨K₁, hK₁, h₁⟩ := norm_nuFac_le hε
  obtain ⟨K₂, hK₂, h₂⟩ := norm_deltaFac_le hε
  set C' := max C 1
  refine ⟨(1 + 1 / ε) * C' * K₁ * K₂, by positivity, fun c d hc hd s hs h1 ↦ ?_⟩
  have hz := norm_riemannZeta_le hε hs h1
  have hz' : ‖riemannZeta s‖ ≤ (1 + 1 / ε) * (‖s - 1‖⁻¹ + 1 + ‖s‖) := by
    refine hz.trans ?_
    have h0 : 0 ≤ ‖s - 1‖⁻¹ := by positivity
    have h0' : 0 ≤ ‖s‖ := norm_nonneg _
    have : ‖s‖ / ε = (1 / ε) * ‖s‖ := by ring
    rw [this]
    have h1e : 0 ≤ 1 / ε := by positivity
    nlinarith [mul_nonneg h1e h0]
  have hP : ‖eProd s‖ ≤ C' := (hC s hs).trans (le_max_left _ _)
  rw [zCont, norm_mul, norm_mul, norm_mul]
  calc ‖riemannZeta s‖ * ‖eProd s‖ * ‖nuFac c s‖ * ‖deltaFac c d s‖
      ≤ ((1 + 1 / ε) * (‖s - 1‖⁻¹ + 1 + ‖s‖)) * C' * (K₁ * (c : ℝ) ^ ε) * (K₂ * (d : ℝ) ^ ε) := by
        gcongr
        · exact h₁ c hc s hs
        · exact h₂ c d hd s hs
    _ = (1 + 1 / ε) * C' * K₁ * K₂ * (‖s - 1‖⁻¹ + 1 + ‖s‖) * (c : ℝ) ^ ε * (d : ℝ) ^ ε := by ring

end Young.Hybrid
