/-
Exponential sums: geometric sums, Dirichlet convolutions, and type I sums.
-/
import ThreePrimes.Spacing
import ElliottHalberstam.SiegelWalfiszChar

/-!
# Exponential sums and type I sums

* `e_eq_eC`: our `e` is the `eC` of the large sieve file.
* `norm_sum_Ioc_e_le`, `norm_sum_Ioc_e_mul_distInt_le`: `|∑_{a < n ≤ b} e(nβ)|` is at most
  `b − a` and at most `1/(2‖β‖)`.
* `norm_sum_log_e_le`, `norm_sum_log_e_mul_distInt_le`: the same with weights `log n`, losing
  `2 log(X + 1)`.
* `sum_conv_mul_weight`: `∑_{n ≤ N} (f * g)(n) w(n) = ∑_{m ≤ N} f(m) ∑_{k ≤ N/m} g(k) w(mk)`.
* `sum_typeI_le`: if `G(m) ≤ K N/m` and `G(m) ‖αm‖ ≤ K` for `m ≤ U`, then
  `∑_{m ≤ U} G(m) ≤ K ((4U/q + 1) · 4q(1 + log 2q) + 4q + (8N/q)(1 + log U))`
  when `|α − a/q| ≤ 1/q²`.
-/

open Finset Complex ArithmeticFunction ElliottHalberstam

namespace ThreePrimes

theorem e_eq_eC (x : ℝ) : e x = eC x := by
  simp only [e, eC]
  congr 1
  push_cast
  ring

/-- `∑_{a < n ≤ b} e(nβ) = e((a+1)β) ∑_{k < b - a} e(kβ)`. -/
theorem sum_Ioc_e_eq (a b : ℕ) (β : ℝ) :
    ∑ n ∈ Ioc a b, e (n * β) = e ((a + 1 : ℕ) * β) * ∑ k ∈ range (b - a), eC (k * β) := by
  rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range, mul_sum]
  have : b + 1 - (a + 1) = b - a := by omega
  rw [this]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← e_eq_eC, ← e_add]
  congr 1
  push_cast
  ring

theorem norm_sum_Ioc_e_le (a b : ℕ) (β : ℝ) : ‖∑ n ∈ Ioc a b, e (n * β)‖ ≤ (b - a : ℕ) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_e, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, le_refl]

theorem norm_sum_Ioc_e_mul_distInt_le (a b : ℕ) (β : ℝ) :
    ‖∑ n ∈ Ioc a b, e (n * β)‖ * (2 * distInt β) ≤ 1 := by
  rw [sum_Ioc_e_eq, norm_mul, norm_e, one_mul]
  exact norm_dirichlet_mul_le _ β

/-- Partial summation against `log`. -/
theorem norm_sum_log_e_le_aux (X : ℕ) (β : ℝ) {B : ℝ}
    (hB : ∀ m, m ≤ X + 1 → ‖∑ n ∈ range m, eC (n * β)‖ ≤ B) :
    ‖∑ n ∈ Ioc 0 X, (Real.log n : ℂ) * e (n * β)‖ ≤ B * (2 * Real.log (X + 1)) := by
  have h0 : ∑ n ∈ Ioc 0 X, (Real.log n : ℂ) * e (n * β) =
      ∑ n ∈ Ico 0 (X + 1), eC (n * β) * ((Real.log n : ℝ) : ℂ) := by
    have hI : Ioc 0 X = (Ico 0 (X + 1)).erase 0 := by ext n; simp; omega
    rw [hI, sum_erase _ (by simp)]
    exact sum_congr rfl fun n _ ↦ by rw [e_eq_eC]; ring
  rw [h0]
  have := norm_sum_mul_le_abel' (fun n ↦ eC (n * β)) (fun n ↦ ((Real.log n : ℝ) : ℂ)) B 0
    (X + 1) (by omega) (fun m _ hm ↦ by rw [← range_eq_Ico]; exact hB m hm)
  refine this.trans ?_
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by omega))
  apply mul_le_mul_of_nonneg_left _ hB0
  have htel : ∑ n ∈ Ico 0 (X + 1), ‖((Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) -
      ((Real.log (n : ℝ) : ℝ) : ℂ)‖ = Real.log ((X + 1 : ℕ) : ℝ) := by
    rw [← range_eq_Ico]
    have : ∀ n ∈ range (X + 1), ‖((Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) -
        ((Real.log (n : ℝ) : ℝ) : ℂ)‖ =
          Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      intro n _
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : (0 : ℝ) < n := by exact_mod_cast hn
        exact sub_nonneg.2 (Real.log_le_log this (by push_cast; linarith))
    rw [sum_congr rfl this, sum_range_sub (fun n ↦ Real.log (n : ℝ))]
    simp
  simp only [Nat.cast_add, Nat.cast_one] at htel ⊢
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by
    have : (0 : ℝ) ≤ X := by positivity
    linarith))]
  convert le_of_eq (show Real.log (X + 1) + Real.log (X + 1) = 2 * Real.log (X + 1) by ring)
    using 2

theorem norm_sum_log_e_le (X : ℕ) (β : ℝ) :
    ‖∑ n ∈ Ioc 0 X, (Real.log n : ℂ) * e (n * β)‖ ≤ (X + 1) * (2 * Real.log (X + 1)) := by
  refine norm_sum_log_e_le_aux X β (fun m hm ↦ ?_)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_eC, sum_const, card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast hm

theorem norm_sum_log_e_mul_distInt_le (X : ℕ) (β : ℝ) :
    ‖∑ n ∈ Ioc 0 X, (Real.log n : ℂ) * e (n * β)‖ * (2 * distInt β) ≤ 2 * Real.log (X + 1) := by
  have hlog : 0 ≤ Real.log (X + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ X := by positivity
    linarith)
  rcases (distInt_nonneg β).eq_or_lt with h | h
  · rw [← h]; simp; positivity
  · have := norm_sum_log_e_le_aux X β (B := 1 / (2 * distInt β)) (fun m _ ↦ by
      rw [le_div_iff₀ (by positivity)]
      exact norm_dirichlet_mul_le m β)
    calc _ ≤ 1 / (2 * distInt β) * (2 * Real.log (X + 1)) * (2 * distInt β) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 * Real.log (X + 1) := by field_simp

/-- `∑_{n ≤ N} (f * g)(n) w(n) = ∑_{m ≤ N} f(m) ∑_{k ≤ N/m} g(k) w(mk)`. -/
theorem sum_conv_mul_weight (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((f * g) n : ℂ) * w n =
      ∑ m ∈ Ioc 0 N, (f m : ℂ) * ∑ k ∈ Ioc 0 (N / m), (g k : ℂ) * w (m * k) := by
  simp only [mul_apply, ofReal_sum, sum_mul]
  trans ∑ n ∈ Ioc 0 N, ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N with x.1 * x.2 = n,
      ((f x.1 * g x.2 : ℝ) : ℂ) * w (x.1 * x.2)
  · refine sum_congr rfl fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn.1.ne' hn.2]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [(mem_filter.1 hx).2]
  · simp_rw [sum_filter]
    rw [sum_comm, sum_product]
    refine sum_congr rfl fun m hm ↦ ?_
    simp only [mem_Ioc] at hm
    rw [mul_sum]
    have : ∀ k ∈ Ioc 0 N, (∑ n ∈ Ioc 0 N, if m * k = n then
        ((f m * g k : ℝ) : ℂ) * w (m * k) else 0) =
        if k ≤ N / m then (f m : ℂ) * ((g k : ℂ) * w (m * k)) else 0 := by
      intro k hk
      simp only [mem_Ioc] at hk
      rw [sum_ite_eq]
      have hiff : m * k ∈ Ioc 0 N ↔ k ≤ N / m := by
        rw [mem_Ioc, Nat.le_div_iff_mul_le hm.1]
        constructor
        · intro h; rw [mul_comm]; exact h.2
        · intro h; exact ⟨Nat.mul_pos hm.1 hk.1, by rw [mul_comm]; exact h⟩
      by_cases h : k ≤ N / m
      · rw [if_pos (hiff.2 h), if_pos h]; push_cast; ring
      · rw [if_neg (fun h' ↦ h (hiff.1 h')), if_neg h]
    rw [sum_congr rfl this, ← sum_filter]
    apply sum_congr _ (fun _ _ ↦ rfl)
    ext k
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2.trans (Nat.div_le_self _ _)⟩, h2⟩

/-- **Type I sums.** If `|α − a/q| ≤ 1/q²` with `(a, q) = 1`, `q ≥ 2`, and `G(m) ≤ K N/m`,
`G(m) ‖αm‖ ≤ K` for `1 ≤ m ≤ U`, then
`∑_{m ≤ U} G(m) ≤ K ((4U/q + 1) 4q(1 + log 2q) + 4q + (8N/q)(1 + log U))`. -/
theorem sum_typeI_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U : ℕ} {K : ℝ} (hK : 0 < K) (G : ℕ → ℝ)
    (hGN : ∀ m ∈ Ioc 0 U, G m ≤ K * (N / m)) (hGd : ∀ m ∈ Ioc 0 U, G m * distInt (α * m) ≤ K) :
    ∑ m ∈ Ioc 0 U, G m ≤
      K * ((4 * U / q + 1) * (4 * q * (1 + Real.log (2 * q))) + 4 * q +
        8 * N / q * (1 + Real.log U)) := by
  set L := q / 2 with hL
  have hL1 : 1 ≤ L := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hqL : (q : ℝ) ≤ 4 * L := by
    have : q ≤ 4 * L := by omega
    exact_mod_cast this
  set n := U / L + 1 with hn
  set B : ℝ := 4 * q * (1 + Real.log (2 * q)) with hBdef
  have hlog2q : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith)
  have hB0 : 0 ≤ B := by positivity
  set Y : ℕ → ℝ := fun i ↦ if i = 0 then 2 * q else N / (i * L) with hY
  set f : ℕ → ℕ := fun m ↦ (m - 1) / L with hf
  have hmaps : ∀ m ∈ Ioc 0 U, f m ∈ range n := by
    intro m hm
    simp only [mem_Ioc] at hm
    simp only [mem_range, hf, hn]
    have : (m - 1) / L ≤ U / L := Nat.div_le_div_right (by omega)
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ i ∈ range n, ∑ m ∈ (Ioc 0 U).filter (fun m ↦ f m = i), G m ≤
      K * (2 * Y i + B) := by
    intro i _
    set s := (Ioc 0 U).filter (fun m ↦ f m = i) with hs
    have hmem : ∀ m ∈ s, 0 < m ∧ m ≤ U ∧ i * L < m ∧ m ≤ i * L + L := by
      intro m hm
      simp only [hs, mem_filter, mem_Ioc, hf] at hm
      obtain ⟨⟨h1, h2⟩, h3⟩ := hm
      refine ⟨h1, h2, ?_, ?_⟩
      · have := Nat.div_mul_le_self (m - 1) L
        rw [h3] at this
        omega
      · have := Nat.lt_div_mul_add (a := m - 1) (b := L) (by omega)
        rw [h3] at this
        omega
    have hδ : (0 : ℝ) < 1 / (2 * q) := by positivity
    have hδ1 : 1 / (2 * (q : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    have hsep : ∀ m ∈ s, ∀ m' ∈ s, m ≠ m' → 1 / (2 * q) ≤ distInt (α * m - α * m') := by
      intro m hm m' hm' hne
      obtain ⟨_, _, h3, h4⟩ := hmem m hm
      obtain ⟨_, _, h3', h4'⟩ := hmem m' hm'
      have hdq : 2 * |(m : ℤ) - m'| ≤ q := by
        have : 2 * L ≤ q := Nat.mul_div_le q 2
        rcases abs_cases ((m : ℤ) - m') with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega
      have := le_distInt_mul (by omega) hcop hα (by omega : (m : ℤ) - m' ≠ 0) hdq
      rwa [show α * (((m : ℤ) - m' : ℤ) : ℝ) = α * m - α * m' by push_cast; ring] at this
    have hYi : 0 ≤ Y i := by simp only [hY]; split_ifs <;> positivity
    have hgY : ∀ m ∈ s, G m / K ≤ Y i := by
      intro m hm
      obtain ⟨h1, h2, h3, h4⟩ := hmem m hm
      have hmU : m ∈ Ioc 0 U := mem_Ioc.2 ⟨h1, h2⟩
      rw [div_le_iff₀ hK]
      simp only [hY]
      split_ifs with hi
      · -- first block: `‖αm‖ ≥ 1/(2q)`
        subst hi
        have hdq : 2 * |(m : ℤ)| ≤ q := by
          have : 2 * L ≤ q := Nat.mul_div_le q 2
          rw [abs_of_nonneg (by positivity)]
          omega
        have hd := le_distInt_mul (by omega) hcop hα (by omega : (m : ℤ) ≠ 0) hdq
        push_cast at hd
        have hd0 : 0 < distInt (α * m) := lt_of_lt_of_le hδ hd
        have := hGd m hmU
        have hG : G m ≤ K / distInt (α * m) := by rw [le_div_iff₀ hd0]; exact this
        calc G m ≤ K / distInt (α * m) := hG
          _ ≤ K / (1 / (2 * q)) := div_le_div_of_nonneg_left hK.le hδ hd
          _ = 2 * q * K := by field_simp
      · have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
        have hm0 : (0 : ℝ) < m := by exact_mod_cast h1
        have him : (i : ℝ) * L ≤ m := by
          have : i * L ≤ m := by omega
          exact_mod_cast this
        calc G m ≤ K * (N / m) := hGN m hmU
          _ ≤ K * (N / (i * L)) := by
              apply mul_le_mul_of_nonneg_left _ hK.le
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) him
          _ = N / (i * L) * K := by ring
    have hgd : ∀ m ∈ s, G m / K * distInt (α * m) ≤ 1 := by
      intro m hm
      obtain ⟨h1, h2, _, _⟩ := hmem m hm
      rw [div_mul_eq_mul_div, div_le_one hK]
      exact hGd m (mem_Ioc.2 ⟨h1, h2⟩)
    have := sum_min_spaced_le (fun m : ℕ ↦ α * m) s hδ hδ1 hsep hYi (fun m ↦ G m / K) hgY hgd
    simp only [one_div_one_div] at this
    rw [← sum_div, div_le_iff₀ hK] at this
    calc ∑ m ∈ s, G m ≤ (2 * Y i + 2 / (1 / (2 * q)) * (1 + Real.log (2 * q))) * K := this
      _ = K * (2 * Y i + B) := by rw [hBdef]; field_simp; ring
  refine (sum_le_sum hfiber).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hK.le
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  -- the sum of the `Y i`
  have hYsum : ∑ i ∈ range n, Y i ≤ 2 * q + N / L * (1 + Real.log U) := by
    rw [hn, sum_range_succ', hY]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have h1 : ∑ i ∈ range (U / L), (N : ℝ) / (((i + 1 : ℕ) : ℝ) * L) =
        N / L * ∑ i ∈ Icc 1 (U / L), (1 : ℝ) / i := by
      rw [mul_sum, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      refine sum_congr rfl fun i _ ↦ ?_
      push_cast
      field_simp
      ring
    have h2 := sum_inv_le_one_add_log (U / L)
    have h3 : Real.log ((U / L : ℕ) : ℝ) ≤ Real.log U := by
      rcases Nat.eq_zero_or_pos (U / L) with h | h
      · rw [h]; simp only [Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg U
      · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.div_le_self U L)
    have hNL : (0 : ℝ) ≤ N / L := by positivity
    have : N / L * ∑ i ∈ Icc 1 (U / L), (1 : ℝ) / i ≤ N / L * (1 + Real.log U) :=
      mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hNL
    linarith
  have hn' : (n : ℝ) ≤ 4 * U / q + 1 := by
    have h1 : ((U / L : ℕ) : ℝ) ≤ (U : ℝ) / L := Nat.cast_div_le
    have h3 : (U : ℝ) / L ≤ 4 * U / q := by
      rw [div_le_div_iff₀ hL0 hq0]
      have : (0 : ℝ) ≤ U := by positivity
      nlinarith
    push_cast [hn]
    linarith
  have hNL : (N : ℝ) / L ≤ 4 * N / q := by
    rw [div_le_div_iff₀ hL0 hq0]
    have : (0 : ℝ) ≤ N := by positivity
    nlinarith
  have hlogU : 0 ≤ 1 + Real.log U := by
    have := Real.log_natCast_nonneg U
    linarith
  calc 2 * ∑ i ∈ range n, Y i + (n : ℝ) * B
      ≤ 2 * (2 * q + N / L * (1 + Real.log U)) + (4 * U / q + 1) * B := by
        gcongr
    _ = (4 * U / q + 1) * B + 2 * (2 * q + N / L * (1 + Real.log U)) := by ring
    _ ≤ (4 * U / q + 1) * B + 2 * (2 * q + 4 * N / q * (1 + Real.log U)) := by
        gcongr
    _ = (4 * U / q + 1) * B + 4 * q + 8 * N / q * (1 + Real.log U) := by ring

end ThreePrimes
