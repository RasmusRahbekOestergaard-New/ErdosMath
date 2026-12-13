/-
The singular series of the ternary Goldbach problem.
-/
import ThreePrimes.Ramanujan

/-!
# The singular series

For odd `N` the truncated singular series

`𝔖_P(N) = ∑_{q ≤ P} (μ(q)/φ(q))³ c_q(−N)`

is at least `1/2` once `P ≥ 256` (`re_singular_ge`).

The summand `f(q) = μ(q) c_q(N) / φ(q)³` is multiplicative (`sF`, `isMultiplicative_sF`), so
`∏_{p ≤ P} (1 + f(p)) = ∑_{t ⊆ {p ≤ P}} f(∏ t)`.  The terms with `∏ t ≤ P` are exactly
`∑_{q ≤ P} f(q)` (non-squarefree `q` have `f(q) = 0`), and the others are bounded with
`|f(q)| ≤ 4 q^{-3/2}` (`sq_sF_prod_mul_le`) by `8/√P`.  At primes
`f(p) = (1 − p [p ∣ N])/(p − 1)³`; for odd `N`, `f(2) = 1` and `1 + f(p) ≥ 1 − 1/(p−1)²`,
so the product is at least `2 ∏_{2 ≤ m ≤ P} (1 − 1/m²) = (P+1)/P ≥ 1`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

/-- `d ↦ d [d ∣ N]`. -/
def gDiv (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d ↦ if d ≠ 0 ∧ d ∣ N then (d : ℝ) else 0, by simp⟩

theorem gDiv_apply (N d : ℕ) : gDiv N d = if d ≠ 0 ∧ d ∣ N then (d : ℝ) else 0 := rfl

theorem isMultiplicative_gDiv (N : ℕ) : (gDiv N).IsMultiplicative := by
  refine ⟨by simp [gDiv_apply], fun {m n} hmn ↦ ?_⟩
  simp only [gDiv_apply]
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  by_cases h : m * n ∣ N
  · rw [if_pos ⟨hmn0, h⟩, if_pos ⟨hm, dvd_trans (dvd_mul_right m n) h⟩,
      if_pos ⟨hn, dvd_trans (dvd_mul_left n m) h⟩]
    push_cast; ring
  · rw [if_neg (fun h' ↦ h h'.2)]
    by_cases hmN : m ∣ N
    · by_cases hnN : n ∣ N
      · exact absurd (hmn.mul_dvd_of_dvd_of_dvd hmN hnN) h
      · rw [if_neg (show ¬ (n ≠ 0 ∧ n ∣ N) from fun h' ↦ hnN h'.2)]; ring
    · rw [if_neg (show ¬ (m ≠ 0 ∧ m ∣ N) from fun h' ↦ hmN h'.2)]; ring

/-- `n ↦ φ(n)⁻³`. -/
noncomputable def invTot3 : ArithmeticFunction ℝ :=
  ⟨fun n ↦ ((n.totient : ℝ) ^ 3)⁻¹, by simp⟩

theorem invTot3_apply (n : ℕ) : invTot3 n = ((n.totient : ℝ) ^ 3)⁻¹ := rfl

theorem isMultiplicative_invTot3 : invTot3.IsMultiplicative := by
  refine ⟨by simp [invTot3_apply], fun {m n} hmn ↦ ?_⟩
  simp only [invTot3_apply, Nat.totient_mul hmn]
  push_cast
  rw [mul_pow, mul_inv]

/-- The summand `μ(q) c_q(N) φ(q)⁻³` of the singular series. -/
noncomputable def sF (N : ℕ) : ArithmeticFunction ℝ :=
  pmul (pmul (μ : ArithmeticFunction ℝ) (gDiv N * (μ : ArithmeticFunction ℝ))) invTot3

theorem isMultiplicative_sF (N : ℕ) : (sF N).IsMultiplicative :=
  (isMultiplicative_moebius.intCast.pmul
    ((isMultiplicative_gDiv N).mul isMultiplicative_moebius.intCast)).pmul
    isMultiplicative_invTot3

theorem sF_apply (N q : ℕ) :
    sF N q = (μ q : ℝ) * (gDiv N * (μ : ArithmeticFunction ℝ)) q * ((q.totient : ℝ) ^ 3)⁻¹ := by
  simp [sF, pmul_apply, invTot3_apply]

/-- `(g * μ)(q) = c_q(−N)`. -/
theorem gDiv_mul_moebius_eq_ram {q : ℕ} (hq : 0 < q) (N : ℕ) :
    (((gDiv N * (μ : ArithmeticFunction ℝ)) q : ℝ) : ℂ) = ram q (-(N : ℤ)) := by
  rw [ram_eq_sum_divisors hq, mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b ↦ gDiv N a * (μ : ArithmeticFunction ℝ) b), sum_filter]
  push_cast
  refine sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  simp only [gDiv_apply, intCoe_apply, Int.dvd_neg, Int.natCast_dvd_natCast]
  by_cases h : d ∣ N
  · simp [h, hd0]
  · simp [h]

theorem abs_gDiv_mul_moebius_le (N q : ℕ) :
    |(gDiv N * (μ : ArithmeticFunction ℝ)) q| ≤ q.totient := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have := norm_ram_le q (-(N : ℤ))
  rw [← gDiv_mul_moebius_eq_ram hq, Complex.norm_real, Real.norm_eq_abs] at this
  exact this

theorem moebius_cube (q : ℕ) : (μ q : ℝ) ^ 3 = μ q := by
  by_cases h : μ q = 0
  · simp [h]
  · rcases moebius_ne_zero_iff_eq_or.1 h with h | h <;> norm_num [h]

/-- The summand in complex form. -/
theorem term_eq_sF {q : ℕ} (hq : 0 < q) (N : ℕ) :
    (((μ q : ℤ) : ℂ) / q.totient) ^ 3 * ram q (-(N : ℤ)) = (sF N q : ℂ) := by
  rw [sF_apply, ← gDiv_mul_moebius_eq_ram hq, div_pow]
  have h3 : ((μ q : ℤ) : ℂ) ^ 3 = ((μ q : ℤ) : ℂ) := by
    exact_mod_cast congrArg (fun x : ℝ ↦ (x : ℂ)) (moebius_cube q)
  rw [h3]
  push_cast
  ring

/-- `|f(q)| ≤ 1/φ(q)²`. -/
theorem abs_sF_le (N q : ℕ) : |sF N q| ≤ 1 / (q.totient : ℝ) ^ 2 := by
  rw [sF_apply]
  have hμ : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have hg := abs_gDiv_mul_moebius_le N q
  rcases Nat.eq_zero_or_pos q.totient with h0 | hpos
  · simp [h0]
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast hpos
  rw [abs_mul, abs_mul, abs_inv, abs_of_pos (pow_pos hφ 3)]
  calc _ ≤ 1 * q.totient * ((q.totient : ℝ) ^ 3)⁻¹ := by gcongr
    _ = 1 / (q.totient : ℝ) ^ 2 := by field_simp

/-- The value at a prime: `f(p) = (1 − p [p ∣ N]) / (p − 1)³`. -/
theorem sF_prime {p : ℕ} (hp : p.Prime) (N : ℕ) :
    sF N p = (1 - if p ∣ N then (p : ℝ) else 0) / ((p : ℝ) - 1) ^ 3 := by
  have hp1 : (1 : ℕ) ≠ p := hp.one_lt.ne
  rw [sF_apply, mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b ↦ gDiv N a * (μ : ArithmeticFunction ℝ) b), hp.divisors, sum_pair hp1,
    Nat.totient_prime hp]
  simp only [intCoe_apply, moebius_apply_prime hp, Nat.div_one, Nat.div_self hp.pos,
    moebius_apply_one, gDiv_apply]
  have : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_lt.le]; simp
  rw [this]
  have hp0 : p ≠ 0 := hp.ne_zero
  by_cases h : p ∣ N
  · simp [h, hp0]
    field_simp
    ring
  · simp [h, hp0]

/-- `∏_{2 ≤ m ≤ K} (1 − 1/m²) = (K+1)/(2K)`. -/
theorem prod_one_sub_inv_sq (K : ℕ) (hK : 1 ≤ K) :
    ∏ m ∈ Icc 2 K, (1 - 1 / (m : ℝ) ^ 2) = ((K : ℝ) + 1) / (2 * K) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    rw [prod_Icc_succ_top (by omega), ih]
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    push_cast
    have h1 : (1 : ℝ) - 1 / ((K : ℝ) + 1) ^ 2 = K * (K + 2) / (K + 1) ^ 2 := by
      field_simp; ring
    rw [h1]
    field_simp
    ring

/-- The bound `p³/(p−1)⁴ ≤ b(p)` with `b(2) = 8`, `b(3) = 2`, `b(p) = 1` otherwise. -/
noncomputable def bnd (p : ℕ) : ℝ := if p = 2 then 8 else if p = 3 then 2 else 1

theorem cube_le_bnd {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ 3 ≤ bnd p * ((p : ℝ) - 1) ^ 4 := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · norm_num [bnd]
  by_cases h3 : p = 3
  · subst h3; norm_num [bnd]
  have h2 : p ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
  have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
  have h5 : 5 ≤ p := by
    have := hp.two_le
    omega
  simp only [bnd, h2, h3, if_false, one_mul]
  have h5' : (5 : ℝ) ≤ p := by exact_mod_cast h5
  nlinarith [sq_nonneg ((p : ℝ) - 1), sq_nonneg ((p : ℝ) - 5), mul_nonneg (sub_nonneg.2 h5')
    (sq_nonneg ((p : ℝ) - 1))]

theorem prod_bnd_le (t : Finset ℕ) : ∏ p ∈ t, bnd p ≤ 16 := by
  have h1 : ∀ p, 1 ≤ bnd p := by
    intro p; unfold bnd; split_ifs <;> norm_num
  calc ∏ p ∈ t, bnd p = ∏ p ∈ t ∩ {2, 3}, bnd p := by
        refine (prod_subset inter_subset_left fun p hp hnot ↦ ?_).symm
        simp only [mem_inter, mem_insert, mem_singleton, not_and, not_or] at hnot
        obtain ⟨h2, h3⟩ := hnot hp
        simp [bnd, h2, h3]
    _ ≤ ∏ p ∈ ({2, 3} : Finset ℕ), bnd p :=
        prod_le_prod_of_subset_of_one_le inter_subset_right (fun p _ ↦ (zero_le_one.trans (h1 p)))
          fun p _ _ ↦ h1 p
    _ = 16 := by norm_num [bnd]

/-- `f(∏ t)² (∏ t)³ ≤ 16` for a set of primes `t`. -/
theorem sq_sF_prod_mul_le (N : ℕ) (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    sF N (∏ p ∈ t, p) ^ 2 * ((∏ p ∈ t, p : ℕ) : ℝ) ^ 3 ≤ 16 := by
  rw [(isMultiplicative_sF N).map_prod_of_prime t ht]
  push_cast
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
  refine le_trans (prod_le_prod (fun p _ ↦ by positivity) fun p hp ↦ ?_) (prod_bnd_le t)
  have hpp := ht p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have habs : |sF N p| ≤ 1 / ((p : ℝ) - 1) ^ 2 := by
    have := abs_sF_le N p
    rwa [Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one] at this
  have hsq : sF N p ^ 2 ≤ (1 / ((p : ℝ) - 1) ^ 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hb := cube_le_bnd hpp
  calc sF N p ^ 2 * (p : ℝ) ^ 3 ≤ (1 / ((p : ℝ) - 1) ^ 2) ^ 2 * (bnd p * ((p : ℝ) - 1) ^ 4) :=
        mul_le_mul hsq hb (by positivity) (by positivity)
    _ = bnd p := by field_simp

/-- `1/(K √K) ≤ 2/√(K−1) − 2/√K`, summed: `∑_{P < q ≤ K} q^{-3/2} ≤ 2/√P`. -/
theorem sum_inv_mul_sqrt_le (P : ℕ) (hP : 1 ≤ P) (K : ℕ) :
    ∑ q ∈ Ioc P K, 1 / ((q : ℝ) * Real.sqrt q) ≤ 2 / Real.sqrt P := by
  rcases le_or_gt K P with hK | hK
  · rw [Ioc_eq_empty (by omega), sum_empty]; positivity
  have key : ∀ K, P ≤ K →
      ∑ q ∈ Ioc P K, 1 / ((q : ℝ) * Real.sqrt q) ≤ 2 / Real.sqrt P - 2 / Real.sqrt K := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ K hK ih =>
      rw [sum_Ioc_succ_top hK, ← sub_add_sub_cancel _ (2 / Real.sqrt K)]
      refine add_le_add ih ?_
      have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
      set s := Real.sqrt K
      set u := Real.sqrt ((K + 1 : ℕ) : ℝ)
      have hs : 0 < s := Real.sqrt_pos.2 hK0
      have hu : 0 < u := Real.sqrt_pos.2 (by positivity)
      have hs2 : s ^ 2 = K := Real.sq_sqrt hK0.le
      have hu2 : u ^ 2 = K + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hsu : s ≤ u := Real.sqrt_le_sqrt (by push_cast; linarith)
      have hcast : ((K + 1 : ℕ) : ℝ) = u ^ 2 := by rw [hu2]; push_cast; ring
      rw [hcast]
      have e1 : 2 / s - 2 / u = 2 / (s * u * (u + s)) := by
        field_simp
        nlinarith
      rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hs hu, mul_le_mul_of_nonneg_left hsu (mul_pos hs hu).le,
        mul_le_mul_of_nonneg_left hsu hu.le]
  have := key K hK.le
  have : 0 ≤ 2 / Real.sqrt K := by positivity
  linarith

/-- The primes up to `P`. -/
def primesLE (P : ℕ) : Finset ℕ := (Icc 1 P).filter Nat.Prime

/-- `∑_{q ≤ P} f(q)` is the part of `∏_{p ≤ P} (1 + f(p))` with `∏ t ≤ P`. -/
theorem sum_Icc_sF_eq (N P : ℕ) :
    ∑ q ∈ Icc 1 P, sF N q =
      ∑ t ∈ (primesLE P).powerset.filter (fun t ↦ ∏ p ∈ t, p ≤ P), sF N (∏ p ∈ t, p) := by
  symm
  refine sum_bij_ne_zero (fun t _ _ ↦ ∏ p ∈ t, p) ?_ ?_ ?_ ?_
  · intro t ht _
    simp only [mem_filter, mem_powerset] at ht
    refine mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 ?_, ht.2⟩
    rw [prod_ne_zero_iff]
    intro p hp
    exact (mem_filter.1 (ht.1 hp)).2.ne_zero
  · intro t₁ h₁ _ t₂ h₂ _ heq
    simp only [mem_filter, mem_powerset, primesLE] at h₁ h₂
    have hp1 : ∀ p ∈ t₁, p.Prime := fun p hp ↦ (mem_filter.1 (h₁.1 hp)).2
    have hp2 : ∀ p ∈ t₂, p.Prime := fun p hp ↦ (mem_filter.1 (h₂.1 hp)).2
    rw [← Nat.primeFactors_prod hp1, ← Nat.primeFactors_prod hp2, heq]
  · intro q hq hne
    have hsq : Squarefree q := by
      refine moebius_ne_zero_iff_squarefree.1 fun h ↦ hne ?_
      rw [sF_apply]; simp [h]
    refine ⟨q.primeFactors, ?_, ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
    · simp only [mem_filter, mem_powerset]
      refine ⟨fun p hp ↦ ?_, ?_⟩
      · have hq' := mem_Icc.1 hq
        simp only [primesLE, mem_filter, mem_Icc]
        exact ⟨⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le,
          (Nat.le_of_mem_primeFactors hp).trans hq'.2⟩, Nat.prime_of_mem_primeFactors hp⟩
      · rw [Nat.prod_primeFactors_of_squarefree hsq]; exact (mem_Icc.1 hq).2
    · rw [Nat.prod_primeFactors_of_squarefree hsq]
      intro h; exact hne h
  · intro t _ _; rfl

theorem prod_one_add_sF_eq (N P : ℕ) :
    ∏ p ∈ primesLE P, (1 + sF N p) =
      ∑ t ∈ (primesLE P).powerset, sF N (∏ p ∈ t, p) := by
  rw [prod_one_add]
  refine sum_congr rfl fun t ht ↦ ?_
  rw [(isMultiplicative_sF N).map_prod_of_prime t fun p hp ↦
    (mem_filter.1 ((mem_powerset.1 ht) hp)).2]

/-- The tail: `|∑_{t, ∏ t > P} f(∏ t)| ≤ 8/√P`. -/
theorem abs_tail_le (N P : ℕ) (hP : 1 ≤ P) :
    |∑ t ∈ (primesLE P).powerset.filter (fun t ↦ ¬ ∏ p ∈ t, p ≤ P), sF N (∏ p ∈ t, p)| ≤
      8 / Real.sqrt P := by
  set A := (primesLE P).powerset.filter (fun t ↦ ¬ ∏ p ∈ t, p ≤ P)
  set K := ∏ p ∈ primesLE P, p
  have hprime : ∀ t ∈ A, ∀ p ∈ t, p.Prime := fun t ht p hp ↦
    (mem_filter.1 ((mem_powerset.1 (mem_filter.1 ht).1) hp)).2
  have hinj : Set.InjOn (fun t : Finset ℕ ↦ ∏ p ∈ t, p) A := by
    intro t₁ h₁ t₂ h₂ heq
    rw [← Nat.primeFactors_prod (hprime t₁ h₁), ← Nat.primeFactors_prod (hprime t₂ h₂)]
    exact congrArg Nat.primeFactors heq
  have hmaps : A.image (fun t : Finset ℕ ↦ ∏ p ∈ t, p) ⊆ Ioc P K := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hq
    have ht' := mem_filter.1 ht
    refine mem_Ioc.2 ⟨by omega, ?_⟩
    exact Nat.le_of_dvd (prod_pos fun p hp ↦ (mem_filter.1 hp).2.pos)
      (prod_dvd_prod_of_subset _ _ _ (mem_powerset.1 ht'.1))
  have hpt : ∀ t ∈ A, |sF N (∏ p ∈ t, p)| ≤
      4 * (1 / (((∏ p ∈ t, p : ℕ) : ℝ) * Real.sqrt ((∏ p ∈ t, p : ℕ) : ℝ))) := by
    intro t ht
    have h16 := sq_sF_prod_mul_le N t (hprime t ht)
    set q : ℝ := ((∏ p ∈ t, p : ℕ) : ℝ)
    have hq : 0 < q := by
      simp only [q]; exact_mod_cast prod_pos fun p hp ↦ (hprime t ht p hp).pos
    have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
    have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
    rw [show (4 : ℝ) * (1 / (q * Real.sqrt q)) = 4 / (q * Real.sqrt q) by ring,
      le_div_iff₀ (by positivity)]
    have : (|sF N (∏ p ∈ t, p)| * (q * Real.sqrt q)) ^ 2 ≤ 4 ^ 2 := by
      rw [mul_pow, sq_abs, mul_pow, hsq]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 this
  have s1 := abs_sum_le_sum_abs (fun t ↦ sF N (∏ p ∈ t, p)) A
  have s2 : ∑ t ∈ A, |sF N (∏ p ∈ t, p)| ≤
      ∑ t ∈ A, 4 * (1 / (((∏ p ∈ t, p : ℕ) : ℝ) * Real.sqrt ((∏ p ∈ t, p : ℕ) : ℝ))) :=
    sum_le_sum hpt
  have s3 : ∑ t ∈ A, 4 * (1 / (((∏ p ∈ t, p : ℕ) : ℝ) * Real.sqrt ((∏ p ∈ t, p : ℕ) : ℝ))) =
      ∑ q ∈ A.image (fun t : Finset ℕ ↦ ∏ p ∈ t, p), 4 * (1 / ((q : ℝ) * Real.sqrt q)) :=
    (sum_image (f := fun q : ℕ ↦ 4 * (1 / ((q : ℝ) * Real.sqrt q))) hinj).symm
  have s4 : ∑ q ∈ A.image (fun t : Finset ℕ ↦ ∏ p ∈ t, p), 4 * (1 / ((q : ℝ) * Real.sqrt q)) ≤
      ∑ q ∈ Ioc P K, 4 * (1 / ((q : ℝ) * Real.sqrt q)) :=
    sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ ↦ by positivity
  have s5 : ∑ q ∈ Ioc P K, 4 * (1 / ((q : ℝ) * Real.sqrt q)) =
      4 * ∑ q ∈ Ioc P K, 1 / ((q : ℝ) * Real.sqrt q) := (mul_sum _ _ _).symm
  have s6 := sum_inv_mul_sqrt_le P hP K
  refine s1.trans (s2.trans ?_)
  rw [s3]
  refine s4.trans ?_
  rw [s5]
  exact (mul_le_mul_of_nonneg_left s6 (by norm_num)).trans_eq (by ring)

/-- For odd `N`: `∏_{p ≤ P} (1 + f(p)) ≥ 1`. -/
theorem one_le_prod_one_add_sF {N : ℕ} (hN : Odd N) {P : ℕ} (hP : 2 ≤ P) :
    1 ≤ ∏ p ∈ primesLE P, (1 + sF N p) := by
  have h2 : 2 ∈ primesLE P := mem_filter.2 ⟨mem_Icc.2 ⟨by norm_num, hP⟩, Nat.prime_two⟩
  rw [← insert_erase h2, prod_insert (notMem_erase 2 _)]
  have hf2 : 1 + sF N 2 = 2 := by
    rw [sF_prime Nat.prime_two]
    have : ¬ 2 ∣ N := by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]
    simp [this]; norm_num
  rw [hf2]
  set E := (primesLE P).erase 2
  have hE : ∀ p ∈ E, p.Prime ∧ 3 ≤ p ∧ p ≤ P := by
    intro p hp
    obtain ⟨hne, hp⟩ := mem_erase.1 hp
    simp only [primesLE, mem_filter, mem_Icc] at hp
    exact ⟨hp.2, by have := hp.2.two_le; omega, hp.1.2⟩
  -- each factor is at least `1 − 1/(p−1)²`
  have hfac : ∀ p ∈ E, 1 - 1 / (((p - 1 : ℕ) : ℝ)) ^ 2 ≤ 1 + sF N p := by
    intro p hp
    obtain ⟨hpp, hp3, -⟩ := hE p hp
    have hc : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [hc, sF_prime hpp]
    have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    split_ifs
    · rw [show (1 - (p : ℝ)) / ((p : ℝ) - 1) ^ 3 = -(1 / ((p : ℝ) - 1) ^ 2) by
        field_simp; ring]
      linarith
    · have : 0 ≤ (1 - (0 : ℝ)) / ((p : ℝ) - 1) ^ 3 := by positivity
      have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
  have hnn : ∀ p ∈ E, 0 ≤ 1 - 1 / (((p - 1 : ℕ) : ℝ)) ^ 2 := by
    intro p hp
    obtain ⟨_, hp3, -⟩ := hE p hp
    have : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ p - 1 by omega)
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  have hinj : Set.InjOn (fun p : ℕ ↦ p - 1) E := by
    intro a ha b hb h
    have := (hE a ha).2.1; have := (hE b hb).2.1
    simp only at h; omega
  have hsub : E.image (fun p : ℕ ↦ p - 1) ⊆ Icc 2 P := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hm
    obtain ⟨_, hp3, hpP⟩ := hE p hp
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have hIcc : ∀ m ∈ Icc 2 P, 0 ≤ 1 - 1 / (m : ℝ) ^ 2 := by
    intro m hm
    have : (2 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.1 hm).1
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  have hlow : ∏ m ∈ Icc 2 P, (1 - 1 / (m : ℝ) ^ 2) ≤ ∏ p ∈ E, (1 + sF N p) := by
    calc ∏ m ∈ Icc 2 P, (1 - 1 / (m : ℝ) ^ 2)
        ≤ ∏ m ∈ E.image (fun p : ℕ ↦ p - 1), (1 - 1 / (m : ℝ) ^ 2) :=
          prod_le_prod_of_subset_of_le_one hsub hIcc fun m _ _ ↦ by
            have : 0 ≤ 1 / (m : ℝ) ^ 2 := by positivity
            linarith
      _ = ∏ p ∈ E, (1 - 1 / (((p - 1 : ℕ) : ℝ)) ^ 2) := prod_image hinj
      _ ≤ ∏ p ∈ E, (1 + sF N p) := prod_le_prod hnn hfac
  rw [prod_one_sub_inv_sq P (by omega)] at hlow
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have : (1 : ℝ) / 2 ≤ (P + 1) / (2 * P) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  linarith

/-- **The singular series is bounded below**: `∑_{q ≤ P} f(q) ≥ 1/2` for odd `N`, `P ≥ 256`. -/
theorem half_le_sum_sF {N : ℕ} (hN : Odd N) {P : ℕ} (hP : 256 ≤ P) :
    1 / 2 ≤ ∑ q ∈ Icc 1 P, sF N q := by
  have hprod := one_le_prod_one_add_sF hN (P := P) (by omega)
  rw [prod_one_add_sF_eq, ← sum_filter_add_sum_filter_not _ (fun t ↦ ∏ p ∈ t, p ≤ P),
    ← sum_Icc_sF_eq] at hprod
  have htail := abs_tail_le N P (by omega)
  have hsqrt : (16 : ℝ) ≤ Real.sqrt P := by
    rw [show (16 : ℝ) = Real.sqrt 256 by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hP)
  have h8 : 8 / Real.sqrt P ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have := (abs_le.1 htail).2
  linarith

/-- **The singular series**, complex form: for odd `N` and `P ≥ 256`,
`Re ∑_{q ≤ P} (μ(q)/φ(q))³ c_q(−N) ≥ 1/2`. -/
theorem re_singular_ge {N : ℕ} (hN : Odd N) {P : ℕ} (hP : 256 ≤ P) :
    1 / 2 ≤ (∑ q ∈ Icc 1 P, (((μ q : ℤ) : ℂ) / q.totient) ^ 3 * ram q (-(N : ℤ))).re := by
  rw [sum_congr rfl fun q hq ↦ term_eq_sF (mem_Icc.1 hq).1 N, ← Complex.ofReal_sum,
    Complex.ofReal_re]
  exact half_le_sum_sF hN hP

end ThreePrimes
