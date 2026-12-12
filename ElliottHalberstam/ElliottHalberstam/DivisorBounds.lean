import Mathlib

/-!
# Elementary bounds for the divisor function and for Euler's totient

Tools for comparing the `ψ` and `ϑ` forms of the Elliott–Halberstam conjecture:

* `card_divisors_le_two_mul_sqrt`: `d(n) ≤ 2 √n`;
* `card_divisors_mul_le`: `d(ab) ≤ d(a) d(b)`;
* `sum_card_divisors_le`: `∑_{u ≤ N} d(u) ≤ N (1 + log N)`;
* `le_totient_mul`: `q ≤ φ(q) (log₂ q + 1)`;
* `sum_inv_totient_le`: `∑_{q ≤ Q} 1/φ(q) ≤ (log₂ Q + 1)(1 + log Q)`.
-/

open Finset

namespace ElliottHalberstam

/-- `d(n) ≤ 2 √n`. -/
theorem card_divisors_le_two_mul_sqrt (n : ℕ) : #n.divisors ≤ 2 * Nat.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set s := Nat.sqrt n with hs
  have hsplit : n.divisors = {d ∈ n.divisors | d ≤ s} ∪ {d ∈ n.divisors | ¬ d ≤ s} :=
    (filter_union_filter_not_eq _ _).symm
  have hA : #{d ∈ n.divisors | d ≤ s} ≤ s := by
    have : {d ∈ n.divisors | d ≤ s} ⊆ Icc 1 s := fun d hd ↦ by
      rw [mem_filter, Nat.mem_divisors] at hd
      exact mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos hd.1.1 hn, hd.2⟩
    simpa using card_le_card this
  have hB : #{d ∈ n.divisors | ¬ d ≤ s} ≤ s := by
    have hmaps : ∀ d ∈ {d ∈ n.divisors | ¬ d ≤ s}, n / d ∈ Icc 1 s := by
      intro d hd
      rw [mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdn, -⟩, hds⟩ := hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
      refine mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd hn hdn) hdpos, ?_⟩
      have h1 : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
      have h2 : n / d < s + 1 := by
        rw [Nat.div_lt_iff_lt_mul hdpos]
        calc n < (s + 1) * (s + 1) := h1
          _ ≤ (s + 1) * d := Nat.mul_le_mul_left _ (by omega)
      omega
    have hinj : Set.InjOn (fun d ↦ n / d) ({d ∈ n.divisors | ¬ d ≤ s} : Finset ℕ) := by
      intro d hd d' hd' h
      simp only [coe_filter, Nat.mem_divisors] at hd hd'
      have e1 := Nat.div_div_self hd.1.1 hn.ne'
      have e2 := Nat.div_div_self hd'.1.1 hn.ne'
      simp only at h
      rw [← e1, ← e2, h]
    simpa using card_le_card_of_injOn _ hmaps hinj
  calc #n.divisors ≤ #{d ∈ n.divisors | d ≤ s} + #{d ∈ n.divisors | ¬ d ≤ s} := by
        conv_lhs => rw [hsplit]
        exact card_union_le _ _
    _ ≤ 2 * s := by omega

/-- `d(ab) ≤ d(a) d(b)`. -/
theorem card_divisors_mul_le (a b : ℕ) : #(a * b).divisors ≤ #a.divisors * #b.divisors := by
  rw [Nat.divisors_mul]
  exact card_mul_le

/-- `∑_{u ≤ N} d(u) ≤ N (1 + log N)`. -/
theorem sum_card_divisors_le (N : ℕ) :
    ((∑ u ∈ Icc 1 N, #u.divisors : ℕ) : ℝ) ≤ N * (1 + Real.log N) := by
  have h1 : ∑ u ∈ Icc 1 N, #u.divisors ≤ ∑ e ∈ Icc 1 N, N / e := by
    calc ∑ u ∈ Icc 1 N, #u.divisors
        ≤ ∑ u ∈ Icc 1 N, #{e ∈ Icc 1 N | e ∣ u} := by
          refine sum_le_sum fun u hu ↦ card_le_card fun e he ↦ ?_
          rw [Nat.mem_divisors] at he
          rw [mem_Icc] at hu
          have := Nat.le_of_dvd (by omega) he.1
          exact mem_filter.2 ⟨mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos he.1 (by omega), by omega⟩, he.1⟩
      _ = ∑ e ∈ Icc 1 N, #{u ∈ Icc 1 N | e ∣ u} :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ = ∑ e ∈ Icc 1 N, N / e := by
          refine sum_congr rfl fun e _ ↦ ?_
          rw [← Nat.Ioc_filter_dvd_card_eq_div N e]
          rfl
  calc ((∑ u ∈ Icc 1 N, #u.divisors : ℕ) : ℝ) ≤ ((∑ e ∈ Icc 1 N, N / e : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ e ∈ Icc 1 N, (N : ℝ) * (e : ℝ)⁻¹ := by
        push_cast
        exact sum_le_sum fun e _ ↦ by rw [← div_eq_mul_inv]; exact Nat.cast_div_le
    _ = N * (harmonic N : ℝ) := by
        rw [← mul_sum, harmonic_eq_sum_Icc]; push_cast; rfl
    _ ≤ N * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (Nat.cast_nonneg _)

/-- A product of `1 - 1/p` over distinct integers `p ≥ 2` is at least `1 / (number of factors + 1)`. -/
theorem inv_card_add_one_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ((#S : ℝ) + 1)⁻¹ ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m S hm ih =>
    have hmS : m ∉ S := fun h ↦ lt_irrefl _ (hm m h)
    rw [prod_insert hmS, card_insert_of_notMem hmS]
    have ih' := ih fun p hp ↦ hS p (mem_insert_of_mem hp)
    -- `S ⊆ [2, m)`, so `#S + 2 ≤ m`
    have hcard : #S + 2 ≤ m := by
      have hsub : S ⊆ Ico 2 m := fun p hp ↦
        mem_Ico.2 ⟨hS p (mem_insert_of_mem hp), hm p hp⟩
      have := card_le_card hsub
      have hm2 := hS m (mem_insert_self _ _)
      simp at this
      omega
    have hmR : ((#S : ℝ) + 2) ≤ m := by exact_mod_cast hcard
    have hpos : (0 : ℝ) < (#S : ℝ) + 1 := by positivity
    have h1 : ((#S : ℝ) + 1) / ((#S : ℝ) + 2) ≤ 1 - (m : ℝ)⁻¹ := by
      have : (m : ℝ)⁻¹ ≤ ((#S : ℝ) + 2)⁻¹ := inv_anti₀ (by positivity) hmR
      have e : ((#S : ℝ) + 1) / ((#S : ℝ) + 2) = 1 - ((#S : ℝ) + 2)⁻¹ := by
        field_simp; ring
      rw [e]; linarith
    calc (((#S + 1 : ℕ) : ℝ) + 1)⁻¹ = ((#S : ℝ) + 1) / ((#S : ℝ) + 2) * ((#S : ℝ) + 1)⁻¹ := by
          push_cast; field_simp; ring
      _ ≤ (1 - (m : ℝ)⁻¹) * ∏ p ∈ S, (1 - (p : ℝ)⁻¹) :=
          mul_le_mul h1 ih' (by positivity) (le_trans (by positivity) h1)

/-- `q ≤ φ(q) (log₂ q + 1)`. -/
theorem le_totient_mul (q : ℕ) : q ≤ q.totient * (Nat.log 2 q + 1) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hω : #q.primeFactors ≤ Nat.log 2 q := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    calc 2 ^ #q.primeFactors ≤ ∏ p ∈ q.primeFactors, p :=
          pow_card_le_prod _ _ _ fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hprod := inv_card_add_one_le_prod q.primeFactors
    fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
  have htot : (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := Nat.totient_eq_mul_prod_factors q
    have h2 : ((q.totient : ℚ) : ℝ) = ((q * ∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
      rw [this]
    push_cast at h2
    exact h2
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hR : (q : ℝ) ≤ (q.totient : ℝ) * ((Nat.log 2 q : ℝ) + 1) := by
    rw [htot]
    have hc : ((#q.primeFactors : ℝ) + 1) ≤ (Nat.log 2 q : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ hω
    have hpos : (0 : ℝ) < (#q.primeFactors : ℝ) + 1 := by positivity
    calc (q : ℝ) = q * (((#q.primeFactors : ℝ) + 1)⁻¹ * ((#q.primeFactors : ℝ) + 1)) := by
          field_simp
      _ ≤ q * ((∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) * ((Nat.log 2 q : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hprod hc hpos.le
            (le_trans (by positivity) hprod)) hqR.le
      _ = _ := by ring
  exact_mod_cast hR

/-- `∑_{q ≤ Q} 1/φ(q) ≤ (log₂ Q + 1)(1 + log Q)`. -/
theorem sum_inv_totient_le (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ ≤ ((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q) := by
  calc ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹
      ≤ ∑ q ∈ Icc 1 Q, ((Nat.log 2 Q : ℝ) + 1) * (q : ℝ)⁻¹ := by
        refine sum_le_sum fun q hq ↦ ?_
        rw [mem_Icc] at hq
        have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.1
        have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq.1
        have h := le_totient_mul q
        have hlog : Nat.log 2 q ≤ Nat.log 2 Q := Nat.log_mono_right hq.2
        have hR : (q : ℝ) ≤ (q.totient : ℝ) * ((Nat.log 2 Q : ℝ) + 1) := by
          have : q ≤ q.totient * (Nat.log 2 Q + 1) :=
            h.trans (Nat.mul_le_mul_left _ (by omega))
          exact_mod_cast this
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hφ hqpos]
        linarith
    _ = ((Nat.log 2 Q : ℝ) + 1) * (harmonic Q : ℝ) := by
        rw [← mul_sum, harmonic_eq_sum_Icc]; push_cast; rfl
    _ ≤ ((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log Q) (by positivity)

end ElliottHalberstam
