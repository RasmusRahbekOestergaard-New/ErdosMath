/-
The prime exponential sum near a rational with small denominator.
-/
import ThreePrimes.Ramanujan
import ThreePrimes.ExpSums
import ElliottHalberstam.Basic

/-!
# Major arcs

Let `T(N, β) = ∑_{n ≤ N} e(nβ)`.  If `(a, q) = 1` and
`|ψ(m; q, b) − m/φ(q)| ≤ E` for all `m ≤ N` and all `b` coprime to `q`, then
(`norm_S_sub_major_le`)

`|S(N, a/q + β) − (μ(q)/φ(q)) T(N, β)| ≤ φ(q) E (1 + 2π|β|N) + q log N`.

The proof sorts `n` by its residue `b` mod `q`: `e(na/q) = e(ab/q)`.  The residues prime to `q`
give `ψ(·; q, b)`, handled by partial summation against `e(nβ)` (`norm_sum_res_sub_le`), and
`∑_{(b,q)=1} e(ab/q) = μ(q)` (`ram_of_isCoprime`).  The other residues only see prime powers
`p^k` with `p ∣ q`, which contribute at most `q log N` (`sum_vonMangoldt_not_coprime_le`).
-/

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

/-- `T(N, β) = ∑_{n ≤ N} e(nβ)`. -/
noncomputable def T (N : ℕ) (β : ℝ) : ℂ := ∑ n ∈ Ioc 0 N, e (n * β)

theorem norm_e_sub_one_le (β : ℝ) : ‖e β - 1‖ ≤ 2 * Real.pi * |β| := by
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * β)
  rw [e]
  calc ‖Complex.exp (2 * Real.pi * Complex.I * β) - 1‖
      = ‖Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) - 1‖ := by
        congr 3; push_cast; ring
    _ ≤ ‖(2 * Real.pi * β : ℝ)‖ := this
    _ = 2 * Real.pi * |β| := by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_two]

/-- Prime powers `p^k ≤ N` of a fixed prime `p` carry total weight at most `log N`. -/
theorem sum_vonMangoldt_dvd_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ n ∈ (Ioc 0 N).filter (fun n ↦ p ∣ n), Λ n ≤ Real.log N := by
  have hsub : ∑ n ∈ (Ioc 0 N).filter (fun n ↦ p ∣ n), Λ n =
      ∑ n ∈ (Icc 1 (Nat.log p N)).image (fun k ↦ p ^ k), Λ n := by
    rw [← sum_filter_ne_zero, ← sum_filter_ne_zero (s := (Icc 1 (Nat.log p N)).image _)]
    congr 1
    ext n
    simp only [mem_filter, mem_Ioc, mem_image, mem_Icc, ne_eq]
    constructor
    · rintro ⟨⟨⟨hn0, hnN⟩, hpn⟩, hΛ⟩
      have hpp := vonMangoldt_ne_zero_iff.1 hΛ
      obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
      have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hp hr).1
        (hp.dvd_of_dvd_pow hpn) |>.symm
      subst hrp
      refine ⟨⟨k, ⟨hk, ?_⟩, rfl⟩, hΛ⟩
      exact Nat.le_log_of_pow_le hp.one_lt hnN
    · rintro ⟨⟨k, ⟨hk1, hkN⟩, rfl⟩, hΛ⟩
      refine ⟨⟨⟨Nat.pow_pos hp.pos, ?_⟩, dvd_pow_self p (by omega)⟩, hΛ⟩
      have hN : N ≠ 0 := by
        intro h; subst h; simp at hkN; omega
      exact (Nat.pow_le_pow_right hp.pos hkN).trans (Nat.pow_log_le_self p hN)
  rw [hsub, sum_image (fun x _ y _ h ↦ Nat.pow_right_injective hp.two_le h)]
  have : ∀ k ∈ Icc 1 (Nat.log p N), Λ (p ^ k) = Real.log p := by
    intro k hk
    exact vonMangoldt_apply_pow (by simp only [mem_Icc] at hk; omega : k ≠ 0) |>.trans
      (vonMangoldt_apply_prime hp)
  rw [sum_congr rfl this, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  exact Real.log_le_log (by have := hp.pos; positivity)
    (by exact_mod_cast Nat.pow_log_le_self p hN.ne')

/-- `∑_{n ≤ N, (n, q) > 1} Λ(n) ≤ q log N`. -/
theorem sum_vonMangoldt_not_coprime_le {q : ℕ} (hq : 0 < q) (N : ℕ) :
    ∑ n ∈ (Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n q), Λ n ≤ q * Real.log N := by
  have hpt : ∀ n ∈ (Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n q),
      Λ n ≤ ∑ p ∈ q.primeFactors, if p ∣ n then Λ n else 0 := by
    intro n hn
    simp only [mem_filter] at hn
    by_cases hΛ : Λ n = 0
    · rw [hΛ]; exact sum_nonneg fun _ _ ↦ by split_ifs <;> simp
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 (vonMangoldt_ne_zero_iff.1 hΛ)
    have hpq : p ∣ q := by
      by_contra h
      exact hn.2 (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 h))
    have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpq, hq.ne'⟩
    rw [← sum_erase_add _ _ hmem, if_pos (dvd_pow_self p (by omega))]
    have : 0 ≤ ∑ x ∈ q.primeFactors.erase p, if x ∣ p ^ k then Λ (p ^ k) else 0 :=
      sum_nonneg fun _ _ ↦ by split_ifs <;> simp [vonMangoldt_nonneg]
    linarith
  calc ∑ n ∈ (Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n q), Λ n
      ≤ ∑ n ∈ (Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n q),
          ∑ p ∈ q.primeFactors, if p ∣ n then Λ n else 0 := sum_le_sum hpt
    _ ≤ ∑ n ∈ Ioc 0 N, ∑ p ∈ q.primeFactors, if p ∣ n then Λ n else 0 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
          sum_nonneg fun _ _ ↦ by split_ifs <;> simp [vonMangoldt_nonneg]
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ (Ioc 0 N).filter (fun n ↦ p ∣ n), Λ n := by
        rw [sum_comm]
        exact sum_congr rfl fun p _ ↦ (sum_filter _ _).symm
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log N :=
        sum_le_sum fun p hp ↦ sum_vonMangoldt_dvd_le (Nat.prime_of_mem_primeFactors hp) N
    _ = q.primeFactors.card * Real.log N := by rw [sum_const, nsmul_eq_mul]
    _ ≤ q * Real.log N := by
        apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg N)
        have : q.primeFactors.card ≤ q :=
          (card_le_card (fun p hp ↦ Nat.mem_divisors.2 ⟨Nat.dvd_of_mem_primeFactors hp, hq.ne'⟩)).trans
            (Nat.card_divisors_le_self q)
        exact_mod_cast this

/-- Partial summation for one residue class. -/
theorem norm_sum_res_sub_le (q : ℕ) (b : ℕ) (N : ℕ) (β : ℝ) {E : ℝ}
    (hE : ∀ m ≤ N, |psiMod m q b - m / q.totient| ≤ E) :
    ‖∑ n ∈ (Ioc 0 N).filter (fun n ↦ n % q = b % q), (Λ n : ℂ) * e (n * β) -
      (1 / q.totient : ℂ) * T N β‖ ≤ E * (1 + 2 * Real.pi * |β| * N) := by
  set c : ℕ → ℂ := fun n ↦ ((if n % q = b % q then Λ n else 0 : ℝ) : ℂ) - (1 / q.totient : ℂ)
  have hIoc : Ioc 0 N = Ico 1 (N + 1) := by ext n; simp; omega
  have heq : ∑ n ∈ (Ioc 0 N).filter (fun n ↦ n % q = b % q), (Λ n : ℂ) * e (n * β) -
      (1 / q.totient : ℂ) * T N β = ∑ n ∈ Ico 1 (N + 1), c n * e (n * β) := by
    rw [T, mul_sum, sum_filter, ← sum_sub_distrib, hIoc]
    refine sum_congr rfl fun n _ ↦ ?_
    simp only [c]
    split_ifs <;> push_cast <;> ring
  rw [heq]
  -- partial sums of `c`
  have hpart : ∀ m, 1 ≤ m → m ≤ N + 1 → ‖∑ n ∈ Ico 1 m, c n‖ ≤ E := by
    intro m hm1 hmN
    have hpsi : ∑ n ∈ Ico 1 m, c n =
        ((psiMod ((m - 1 : ℕ) : ℝ) q b - ((m - 1 : ℕ) : ℝ) / q.totient : ℝ) : ℂ) := by
      simp only [c, sum_sub_distrib, sum_const, Nat.card_Ico, psiMod, Nat.floor_natCast]
      have hI : Ico 1 m = Ioc 0 (m - 1) := by ext n; simp; omega
      rw [hI]
      push_cast
      rw [sum_filter]
      congr 1
      · refine sum_congr rfl fun n _ ↦ ?_
        by_cases h : n % q = b % q <;> simp [h, ZMod.natCast_eq_natCast_iff']
      · rw [nsmul_eq_mul]; ring
    rw [hpsi, Complex.norm_real, Real.norm_eq_abs]
    exact hE (m - 1) (by omega)
  have habel := norm_sum_mul_le_abel' c (fun n ↦ e (n * β)) E 1 (N + 1) (by omega) hpart
  refine habel.trans ?_
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE 0 (Nat.zero_le _))
  apply mul_le_mul_of_nonneg_left _ hE0
  rw [norm_e]
  gcongr
  calc ∑ n ∈ Ico 1 (N + 1), ‖e (((n + 1 : ℕ) : ℝ) * β) - e (n * β)‖
      ≤ ∑ _n ∈ Ico 1 (N + 1), 2 * Real.pi * |β| := by
        refine sum_le_sum fun n _ ↦ ?_
        have : e (((n + 1 : ℕ) : ℝ) * β) - e (n * β) = e (n * β) * (e β - 1) := by
          rw [mul_sub, ← e_add, mul_one]; congr 2; push_cast; ring
        rw [this, norm_mul, norm_e, one_mul]
        exact norm_e_sub_one_le β
    _ = 2 * Real.pi * |β| * N := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; push_cast; ring

/-- **Major arcs.** If `(a, q) = 1` and `|ψ(m; q, b) − m/φ(q)| ≤ E` for all `m ≤ N` and all
`b` prime to `q`, then `|S(N, a/q + β) − (μ(q)/φ(q)) T(N, β)| ≤ φ(q) E (1 + 2π|β|N) + q log N`. -/
theorem norm_S_sub_major_le {q : ℕ} (hq : 0 < q) {a : ℤ} (ha : IsCoprime a q) (N : ℕ) (β : ℝ)
    {E : ℝ} (hE : ∀ b ∈ (range q).filter (fun b ↦ Nat.Coprime b q), ∀ m ≤ N,
      |psiMod m q b - m / q.totient| ≤ E) :
    ‖S N (a / q + β) - (((μ q : ℤ) : ℂ) / q.totient) * T N β‖ ≤
      q.totient * (E * (1 + 2 * Real.pi * |β| * N)) + q * Real.log N := by
  set C := (range q).filter (fun b ↦ Nat.Coprime b q) with hC
  set I : ℕ → ℂ := fun b ↦ ∑ n ∈ (Ioc 0 N).filter (fun n ↦ n % q = b),
    (Λ n : ℂ) * e (n * β) with hI
  -- sort by residues
  have hres : ∀ n : ℕ, e (n * ((a : ℝ) / q)) = e ((a : ℝ) * (n % q : ℕ) / q) := by
    intro n
    have hn : (n : ℝ) = q * (n / q : ℕ) + (n % q : ℕ) := by
      have := Nat.div_add_mod n q
      exact_mod_cast this.symm
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    generalize n / q = k at hn ⊢
    have : (n : ℝ) * ((a : ℝ) / q) = ((a * (k : ℤ) : ℤ) : ℝ) + (a : ℝ) * (n % q : ℕ) / q := by
      rw [hn]; push_cast; field_simp
    rw [this, e_add]
    have hint : e ((a * (k : ℤ) : ℤ) : ℝ) = 1 := by
      rw [e_eq_eC]; exact eC_intCast _
    rw [hint, one_mul]
  have hS : S N (a / q + β) = ∑ b ∈ range q, e ((a : ℝ) * b / q) * I b := by
    rw [S]
    have hIcc : Icc 1 N = Ioc 0 N := by ext n; simp; omega
    rw [hIcc]
    have hmaps : ∀ n ∈ Ioc 0 N, n % q ∈ range q := fun n _ ↦ mem_range.2 (Nat.mod_lt n hq)
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [hI, mul_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    have hnb : n % q = b := (mem_filter.1 hn).2
    rw [mul_add, e_add, hres, hnb]
    ring
  -- split the residues
  have hsplit : ∑ b ∈ range q, e ((a : ℝ) * b / q) * I b =
      ∑ b ∈ C, e ((a : ℝ) * b / q) * I b +
        ∑ b ∈ (range q).filter (fun b ↦ ¬ Nat.Coprime b q), e ((a : ℝ) * b / q) * I b :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hram : ∑ b ∈ C, e ((a : ℝ) * b / q) = ((μ q : ℤ) : ℂ) := by
    rw [← ram_of_isCoprime hq ha, ram]
  have hmain : ∑ b ∈ C, e ((a : ℝ) * b / q) * I b - (((μ q : ℤ) : ℂ) / q.totient) * T N β =
      ∑ b ∈ C, e ((a : ℝ) * b / q) * (I b - (1 / q.totient : ℂ) * T N β) := by
    rw [← hram, div_eq_mul_one_div, sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hS, hsplit]
  have hrearr : ∑ b ∈ C, e ((a : ℝ) * b / q) * I b +
      ∑ b ∈ (range q).filter (fun b ↦ ¬ Nat.Coprime b q), e ((a : ℝ) * b / q) * I b -
        (((μ q : ℤ) : ℂ) / q.totient) * T N β =
      (∑ b ∈ C, e ((a : ℝ) * b / q) * I b - (((μ q : ℤ) : ℂ) / q.totient) * T N β) +
        ∑ b ∈ (range q).filter (fun b ↦ ¬ Nat.Coprime b q), e ((a : ℝ) * b / q) * I b := by
    ring
  rw [hrearr, hmain]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- coprime residues
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b ∈ C, ‖e ((a : ℝ) * b / q) * (I b - (1 / q.totient : ℂ) * T N β)‖
        ≤ ∑ _b ∈ C, E * (1 + 2 * Real.pi * |β| * N) := by
          refine sum_le_sum fun b hb ↦ ?_
          rw [norm_mul, norm_e, one_mul]
          have hb' : b < q := mem_range.1 (mem_filter.1 hb).1
          have := norm_sum_res_sub_le q b N β (hE b hb)
          rwa [Nat.mod_eq_of_lt hb'] at this
      _ = q.totient * (E * (1 + 2 * Real.pi * |β| * N)) := by
          rw [sum_const, nsmul_eq_mul]
          congr 1
          rw [Nat.totient_eq_card_coprime, hC]
          congr 2
          ext b
          simp [Nat.coprime_comm]
  · -- the other residues
    have hcop : ∀ n, Nat.Coprime (n % q) q ↔ Nat.Coprime n q := by
      intro n
      rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b ∈ (range q).filter (fun b ↦ ¬ Nat.Coprime b q), ‖e ((a : ℝ) * b / q) * I b‖
        ≤ ∑ b ∈ (range q).filter (fun b ↦ ¬ Nat.Coprime b q),
            ∑ n ∈ ((Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n q)).filter (fun n ↦ n % q = b),
              Λ n := by
          refine sum_le_sum fun b hb ↦ ?_
          have hb' := (mem_filter.1 hb).2
          rw [norm_mul, norm_e, one_mul, hI]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          rw [filter_filter]
          apply sum_congr
          · ext n
            simp only [mem_filter]
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨h1, ?_, h2⟩
              rw [← hcop, h2]; exact hb'
            · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
          · intro n _
            rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg vonMangoldt_nonneg]
      _ = ∑ n ∈ (Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n q), Λ n := by
          apply sum_fiberwise_of_maps_to
          intro n hn
          simp only [mem_filter, mem_range] at hn ⊢
          exact ⟨Nat.mod_lt n hq, by rw [hcop]; exact hn.2⟩
      _ ≤ q * Real.log N := sum_vonMangoldt_not_coprime_le hq N

end ThreePrimes
