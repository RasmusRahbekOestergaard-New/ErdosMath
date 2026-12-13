/-
Type II (bilinear) exponential sums, following Davenport.
-/
import ThreePrimes.ExpSums

/-!
# Type II sums

For `M₁ < m ≤ M₂` and coefficients `|a_m| ≤ A`, `|b_k| ≤ B`, let
`T = ∑_{M₁ < m ≤ M₂} a_m ∑_{k ≤ N/m} b_k e(mkα)`.  By Cauchy–Schwarz,

`|T|² ≤ (∑ |a_m|²) ∑_m |∑_{k ≤ N/m} b_k e(mkα)|²`,

and expanding the square (`sum_normSq_inner_eq`) the second factor is
`∑_{k, k' ≤ K} b_k \bar b_{k'} ∑_m e(m(k − k')α)`, `K = N/M₁`, where `m` runs over an interval
inside `(M₁, M₂]`.  The inner sum is at most `min(M₂ − M₁, 1/(2‖(k − k')α‖))`, so for each `k`
the sum over `k'` is bounded by the basic lemma `sum_min_Ioc_le`.  This gives (`typeII_sq_le`)

`|T|² ≤ (M₂ − M₁) A² · B² K (4K/q + 1)(2(M₂ − M₁) + 4q(1 + log 2q))`.
-/

open Finset Complex ElliottHalberstam

namespace ThreePrimes

/-- The inner sum `∑_{M₁ < m ≤ M₂, mk ≤ N, mk' ≤ N} e(m(k − k')α)`. -/
noncomputable def innerII (α : ℝ) (N M₁ M₂ k k' : ℕ) : ℂ :=
  ∑ m ∈ (Ioc M₁ M₂).filter (fun m ↦ m * k ≤ N ∧ m * k' ≤ N),
    e (m * (α * ((k : ℝ) - k')))

theorem filter_eq_Ioc (N M₁ M₂ k k' : ℕ) (hk : 0 < k) (hk' : 0 < k') :
    (Ioc M₁ M₂).filter (fun m ↦ m * k ≤ N ∧ m * k' ≤ N) =
      Ioc M₁ (min M₂ (min (N / k) (N / k'))) := by
  ext m
  simp only [mem_filter, mem_Ioc, le_min_iff, Nat.le_div_iff_mul_le hk, Nat.le_div_iff_mul_le hk']
  tauto

theorem norm_innerII_le (α : ℝ) (N M₁ M₂ k k' : ℕ) (hk : 0 < k) (hk' : 0 < k') :
    ‖innerII α N M₁ M₂ k k'‖ ≤ (M₂ - M₁ : ℕ) ∧
      ‖innerII α N M₁ M₂ k k'‖ * (2 * distInt (α * ((k : ℝ) - k'))) ≤ 1 := by
  rw [innerII, filter_eq_Ioc N M₁ M₂ k k' hk hk']
  refine ⟨(norm_sum_Ioc_e_le _ _ _).trans ?_, norm_sum_Ioc_e_mul_distInt_le _ _ _⟩
  exact_mod_cast Nat.sub_le_sub_right (min_le_left _ _) M₁

/-- Expanding the square. -/
theorem sum_normSq_inner_eq (α : ℝ) (N M₁ M₂ : ℕ) (hM1 : 1 ≤ M₁) (b : ℕ → ℂ) :
    ((∑ m ∈ Ioc M₁ M₂, ‖∑ k ∈ Ioc 0 (N / m), b k * e (((m * k : ℕ) : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Ioc 0 (N / M₁), ∑ k' ∈ Ioc 0 (N / M₁),
        b k * (starRingEnd ℂ) (b k') * innerII α N M₁ M₂ k k' := by
  set K := N / M₁
  -- extend each inner sum to `k ≤ K`
  have hext : ∀ m ∈ Ioc M₁ M₂, ∑ k ∈ Ioc 0 (N / m), b k * e (((m * k : ℕ) : ℝ) * α) =
      ∑ k ∈ Ioc 0 K, if m * k ≤ N then b k * e (((m * k : ℕ) : ℝ) * α) else 0 := by
    intro m hm
    simp only [mem_Ioc] at hm
    have hm0 : 0 < m := by omega
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ ↦ rfl)
    ext k
    simp only [mem_filter, mem_Ioc]
    have hdiv : N / m ≤ K := Nat.div_le_div_left hm.1.le (by omega)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, h2.trans hdiv⟩, ?_⟩
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm0).1 h2
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, (Nat.le_div_iff_mul_le hm0).2 (by rw [mul_comm]; exact h2)⟩
  rw [sum_congr rfl (fun m hm ↦ by rw [hext m hm])]
  simp only [Complex.ofReal_sum, Complex.ofReal_pow]
  have hsq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * (starRingEnd ℂ) z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  simp_rw [hsq, map_sum, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun k' hk' ↦ ?_
  simp only [mem_Ioc] at hk hk'
  rw [innerII, mul_sum, sum_filter]
  refine sum_congr rfl fun m _ ↦ ?_
  have he : e (((m * k : ℕ) : ℝ) * α) * (starRingEnd ℂ) (e (((m * k' : ℕ) : ℝ) * α)) =
      e (m * (α * ((k : ℝ) - k'))) := by
    rw [← e_neg, ← e_add]
    congr 1
    push_cast
    ring
  by_cases h1 : m * k ≤ N <;> by_cases h2 : m * k' ≤ N <;>
    simp only [h1, h2, if_true, if_false, and_self, and_true, and_false,
      map_zero, mul_zero, zero_mul, map_mul]
  rw [← he]
  ring

/-- For fixed `k`, the sum over `k'` of the inner sums. -/
theorem sum_norm_innerII_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (N M₁ M₂ K k : ℕ) (hk : 0 < k) :
    ∑ k' ∈ Ioc 0 K, ‖innerII α N M₁ M₂ k k'‖ ≤
      (4 * K / q + 1) * (2 * (M₂ - M₁ : ℕ) + 4 * q * (1 + Real.log (2 * q))) := by
  set g : ℤ → ℝ := fun h ↦ if 1 ≤ (k : ℤ) - h ∧ (k : ℤ) - h ≤ K then
    ‖innerII α N M₁ M₂ k ((k : ℤ) - h).toNat‖ else 0 with hg
  have hcast : ∀ h : ℤ, 1 ≤ (k : ℤ) - h → (((k : ℤ) - h).toNat : ℝ) = (k : ℝ) - h := by
    intro h h1
    have : (((k : ℤ) - h).toNat : ℤ) = (k : ℤ) - h := Int.toNat_of_nonneg (by omega)
    have := congrArg (fun z : ℤ ↦ (z : ℝ)) this
    push_cast at this
    exact this
  have hg0 : ∀ h, 0 ≤ g h := fun h ↦ by simp only [hg]; split_ifs <;> positivity
  have hgY : ∀ h, g h ≤ (M₂ - M₁ : ℕ) := fun h ↦ by
    simp only [hg]
    split_ifs with h1
    · exact (norm_innerII_le α N M₁ M₂ k ((k : ℤ) - h).toNat hk (by omega)).1
    · positivity
  have hgd : ∀ h, g h * distInt (α * h) ≤ 1 := fun h ↦ by
    simp only [hg]
    split_ifs with h1
    · have := (norm_innerII_le α N M₁ M₂ k ((k : ℤ) - h).toNat hk (by omega)).2
      rw [hcast h h1.1, sub_sub_cancel] at this
      nlinarith [norm_nonneg (innerII α N M₁ M₂ k ((k : ℤ) - h).toNat),
        distInt_nonneg (α * h)]
    · simp
  have hbij : ∑ k' ∈ Ioc 0 K, ‖innerII α N M₁ M₂ k k'‖ =
      ∑ h ∈ Ioc ((k : ℤ) - K - 1) ((k : ℤ) - K - 1 + K), g h := by
    apply sum_nbij' (fun k' : ℕ ↦ (k : ℤ) - k') (fun h : ℤ ↦ ((k : ℤ) - h).toNat)
    · intro k' hk'
      simp only [mem_Ioc] at hk' ⊢
      constructor <;> omega
    · intro h hh
      simp only [mem_Ioc] at hh ⊢
      constructor <;> omega
    · intro k' _
      simp
    · intro h hh
      simp only [mem_Ioc] at hh
      omega
    · intro k' hk'
      simp only [mem_Ioc] at hk'
      simp only [hg]
      rw [if_pos (by constructor <;> omega)]
      simp
  rw [hbij]
  have hY : (0 : ℝ) ≤ (M₂ - M₁ : ℕ) := by positivity
  have := sum_min_Ioc_le hq hcop hα hY g hg0 hgY hgd ((k : ℤ) - K - 1) K
  linarith

/-- **Davenport's type II bound.** If `|α − a/q| ≤ 1/q²` with `(a, q) = 1`, `q ≥ 2`,
`|a_m| ≤ A` and `|b_k| ≤ B`, then with `K = N/M₁`,
`|∑_{M₁ < m ≤ M₂} a_m ∑_{k ≤ N/m} b_k e(mkα)|² ≤
  (M₂ − M₁) A² · B² K (4K/q + 1)(2(M₂ − M₁) + 4q(1 + log 2q))`. -/
theorem typeII_sq_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (N M₁ M₂ : ℕ) (hM1 : 1 ≤ M₁) {A B : ℝ}
    (am b : ℕ → ℂ) (ha : ∀ m, ‖am m‖ ≤ A) (hb : ∀ k, ‖b k‖ ≤ B) :
    ‖∑ m ∈ Ioc M₁ M₂, am m * ∑ k ∈ Ioc 0 (N / m), b k * e (((m * k : ℕ) : ℝ) * α)‖ ^ 2 ≤
      ((M₂ - M₁ : ℕ) * A ^ 2) * (B ^ 2 * (N / M₁ : ℕ) * ((4 * (N / M₁ : ℕ) / q + 1) *
        (2 * (M₂ - M₁ : ℕ) + 4 * q * (1 + Real.log (2 * q))))) := by
  set K := N / M₁
  set X : ℕ → ℂ := fun m ↦ ∑ k ∈ Ioc 0 (N / m), b k * e (((m * k : ℕ) : ℝ) * α) with hX
  have hA : 0 ≤ A := (norm_nonneg _).trans (ha 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  -- Cauchy–Schwarz
  have hcs : ‖∑ m ∈ Ioc M₁ M₂, am m * X m‖ ^ 2 ≤
      (∑ m ∈ Ioc M₁ M₂, ‖am m‖ ^ 2) * ∑ m ∈ Ioc M₁ M₂, ‖X m‖ ^ 2 := by
    have h1 : ‖∑ m ∈ Ioc M₁ M₂, am m * X m‖ ≤ ∑ m ∈ Ioc M₁ M₂, ‖am m‖ * ‖X m‖ :=
      (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun m _ ↦ norm_mul _ _))
    have h2 := sum_mul_sq_le_sq_mul_sq (Ioc M₁ M₂) (fun m ↦ ‖am m‖) (fun m ↦ ‖X m‖)
    have h0 : 0 ≤ ‖∑ m ∈ Ioc M₁ M₂, am m * X m‖ := norm_nonneg _
    nlinarith
  have hasum : ∑ m ∈ Ioc M₁ M₂, ‖am m‖ ^ 2 ≤ (M₂ - M₁ : ℕ) * A ^ 2 := by
    calc ∑ m ∈ Ioc M₁ M₂, ‖am m‖ ^ 2 ≤ ∑ _m ∈ Ioc M₁ M₂, A ^ 2 :=
          sum_le_sum fun m _ ↦ pow_le_pow_left₀ (norm_nonneg _) (ha m) 2
      _ = (M₂ - M₁ : ℕ) * A ^ 2 := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have hXsum : ∑ m ∈ Ioc M₁ M₂, ‖X m‖ ^ 2 ≤ B ^ 2 * K * ((4 * K / q + 1) *
      (2 * (M₂ - M₁ : ℕ) + 4 * q * (1 + Real.log (2 * q)))) := by
    have heq := sum_normSq_inner_eq α N M₁ M₂ hM1 b
    have hnorm : ∑ m ∈ Ioc M₁ M₂, ‖X m‖ ^ 2 =
        ‖∑ k ∈ Ioc 0 K, ∑ k' ∈ Ioc 0 K, b k * (starRingEnd ℂ) (b k') *
          innerII α N M₁ M₂ k k'‖ := by
      rw [← heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hnorm]
    calc _ ≤ ∑ k ∈ Ioc 0 K, ∑ k' ∈ Ioc 0 K, B ^ 2 * ‖innerII α N M₁ M₂ k k'‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
          refine (norm_sum_le _ _).trans (sum_le_sum fun k' _ ↦ ?_)
          rw [norm_mul, norm_mul, RCLike.norm_conj, sq]
          gcongr
          · exact hb k
          · exact hb k'
      _ = ∑ k ∈ Ioc 0 K, B ^ 2 * ∑ k' ∈ Ioc 0 K, ‖innerII α N M₁ M₂ k k'‖ := by
          simp_rw [mul_sum]
      _ ≤ ∑ _k ∈ Ioc 0 K, B ^ 2 * ((4 * K / q + 1) *
            (2 * (M₂ - M₁ : ℕ) + 4 * q * (1 + Real.log (2 * q)))) := by
          refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_norm_innerII_le hq hcop hα N M₁ M₂ K k (mem_Ioc.1 hk).1
      _ = B ^ 2 * K * ((4 * K / q + 1) *
            (2 * (M₂ - M₁ : ℕ) + 4 * q * (1 + Real.log (2 * q)))) := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]; ring
  refine hcs.trans ?_
  exact mul_le_mul hasum hXsum (sum_nonneg fun _ _ ↦ by positivity) (by positivity)

end ThreePrimes
