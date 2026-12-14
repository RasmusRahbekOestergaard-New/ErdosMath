import Mathlib

/-!
# Two elementary averages over integers free of given primes

* `prod_mul_sum_inv_le`: `∏_{p ∈ s} (1 - 1/p) · ∑_{b ≤ V} 1/b ≤ ∑_{b ≤ V, p ∤ b ∀ p ∈ s} 1/b`;
* `sum_prod_one_add_le`: `∑_{d ≤ t} ∏_{p ∈ s, p ∣ d} (1 + w p) ≤ t ∏_{p ∈ s} (1 + w p / p)`,
  and its consequence `sum_prod_primeFactors_inv_le`: the average of `d / φ(d)` is at most `3`.

Both are proved by induction on the set of primes `s`.
-/

open Finset

namespace Erdos5

open Classical in
/-- The harmonic sum over integers divisible by no prime of `s` is at least
`∏_{p ∈ s} (1 - 1/p)` times the full harmonic sum. -/
theorem prod_mul_sum_inv_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∀ V : ℕ, (∏ p ∈ s, (1 - 1 / (p : ℝ))) * ∑ b ∈ Icc 1 V, 1 / (b : ℝ) ≤
      ∑ b ∈ Icc 1 V with ∀ p ∈ s, ¬ p ∣ b, 1 / (b : ℝ) := by
  induction s using Finset.induction_on with
  | empty => intro V; simp
  | insert p s hps ih =>
    intro V
    have hp : p.Prime := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    set F : ℕ → Finset ℕ := fun V => {b ∈ Icc 1 V | ∀ q ∈ s, ¬ q ∣ b} with hF
    have hfilter : {b ∈ Icc 1 V | ∀ q ∈ insert p s, ¬ q ∣ b} = {b ∈ F V | ¬ p ∣ b} := by
      ext b; simp only [hF, mem_filter, forall_mem_insert]; tauto
    have himage : {b ∈ F V | p ∣ b} = (F (V / p)).image (p * ·) := by
      ext b
      simp only [hF, mem_filter, mem_image, mem_Icc]
      constructor
      · rintro ⟨⟨⟨hb1, hbV⟩, hbs⟩, c, rfl⟩
        refine ⟨c, ⟨⟨?_, ?_⟩, fun q hq hqc => hbs q hq (hqc.mul_left p)⟩, rfl⟩
        · exact Nat.pos_of_ne_zero (by rintro rfl; simp at hb1)
        · rw [Nat.le_div_iff_mul_le hp.pos, mul_comm]; exact hbV
      · rintro ⟨c, ⟨⟨hc1, hcV⟩, hcs⟩, rfl⟩
        rw [Nat.le_div_iff_mul_le hp.pos, mul_comm] at hcV
        refine ⟨⟨⟨Nat.mul_pos hp.pos hc1, hcV⟩, fun q hq hqpc => ?_⟩, dvd_mul_right _ _⟩
        rcases ((hs' q hq).dvd_mul).1 hqpc with h | h
        · exact hps (((Nat.prime_dvd_prime_iff_eq (hs' q hq) hp).1 h) ▸ hq)
        · exact hcs q hq h
    have hsplit : ∑ b ∈ F V with p ∣ b, 1 / (b : ℝ) + ∑ b ∈ F V with ¬ p ∣ b, 1 / (b : ℝ) =
        ∑ b ∈ F V, 1 / (b : ℝ) := sum_filter_add_sum_filter_not _ _ _
    have hdiv : ∑ b ∈ F V with p ∣ b, 1 / (b : ℝ) = 1 / p * ∑ c ∈ F (V / p), 1 / (c : ℝ) := by
      rw [himage, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h), mul_sum]
      refine sum_congr rfl fun c _ => ?_
      push_cast; rw [one_div_mul_one_div]
    have hmono : ∑ c ∈ F (V / p), 1 / (c : ℝ) ≤ ∑ c ∈ F V, 1 / (c : ℝ) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro c hc
      simp only [hF, mem_filter, mem_Icc] at hc ⊢
      exact ⟨⟨hc.1.1, hc.1.2.trans (Nat.div_le_self _ _)⟩, hc.2⟩
    have h1p : 0 ≤ 1 - 1 / (p : ℝ) := by
      rw [sub_nonneg, div_le_one hp0]; exact_mod_cast hp.pos
    have hpinv : 0 ≤ 1 / (p : ℝ) := by positivity
    have hih := ih hs' V
    rw [hfilter, prod_insert hps]
    calc ((1 - 1 / (p : ℝ)) * ∏ q ∈ s, (1 - 1 / (q : ℝ))) * ∑ b ∈ Icc 1 V, 1 / (b : ℝ)
        = (1 - 1 / (p : ℝ)) * ((∏ q ∈ s, (1 - 1 / (q : ℝ))) * ∑ b ∈ Icc 1 V, 1 / (b : ℝ)) := by
          ring
      _ ≤ (1 - 1 / (p : ℝ)) * ∑ b ∈ F V, 1 / (b : ℝ) := mul_le_mul_of_nonneg_left hih h1p
      _ ≤ ∑ b ∈ F V with ¬ p ∣ b, 1 / (b : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left hmono hpinv]

open Classical in
/-- `∑_{d ≤ t} ∏_{p ∈ s, p ∣ d} (1 + w p) ≤ t ∏_{p ∈ s} (1 + w p / p)` for a set `s` of primes
and nonnegative `w`. -/
theorem sum_prod_one_add_le (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    ∀ t : ℕ, ∑ d ∈ Icc 1 t, ∏ p ∈ s with p ∣ d, (1 + w p) ≤
      t * ∏ p ∈ s, (1 + w p / p) := by
  induction s using Finset.induction_on with
  | empty => intro t; simp
  | insert p s hps ih =>
    intro t
    have hp : p.Prime := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    set G : ℕ → ℝ := fun d => ∏ q ∈ s with q ∣ d, (1 + w q) with hG
    have hGnn : ∀ d, 0 ≤ G d := fun d => prod_nonneg fun q _ => by linarith [hw q]
    have hterm : ∀ d, ∏ q ∈ insert p s with q ∣ d, (1 + w q) =
        G d + if p ∣ d then w p * G d else 0 := by
      intro d
      rw [filter_insert]
      split_ifs with h
      · rw [prod_insert (fun h' => hps (mem_filter.1 h').1)]; ring
      · rw [add_zero]
    have hGmul : ∀ c, G (p * c) = G c := by
      intro c
      simp only [hG]
      refine prod_congr (filter_congr fun q hq => ?_) fun _ _ => rfl
      refine ⟨fun h => ?_, fun h => h.mul_left p⟩
      rcases ((hs' q hq).dvd_mul).1 h with h | h
      · exact absurd (((Nat.prime_dvd_prime_iff_eq (hs' q hq) hp).1 h) ▸ hq) hps
      · exact h
    have himage : {d ∈ Icc 1 t | p ∣ d} = (Icc 1 (t / p)).image (p * ·) := by
      ext d
      simp only [mem_filter, mem_image, mem_Icc]
      constructor
      · rintro ⟨⟨hd1, hdt⟩, c, rfl⟩
        refine ⟨c, ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hd1), ?_⟩, rfl⟩
        rw [Nat.le_div_iff_mul_le hp.pos, mul_comm]; exact hdt
      · rintro ⟨c, ⟨hc1, hct⟩, rfl⟩
        rw [Nat.le_div_iff_mul_le hp.pos, mul_comm] at hct
        exact ⟨⟨Nat.mul_pos hp.pos hc1, hct⟩, dvd_mul_right _ _⟩
    have hsecond : ∑ d ∈ Icc 1 t, (if p ∣ d then w p * G d else 0) =
        w p * ∑ c ∈ Icc 1 (t / p), G c := by
      rw [← sum_filter, himage, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
        mul_sum]
      exact sum_congr rfl fun c _ => by rw [hGmul]
    have h1 := ih hs' t
    have h2 := ih hs' (t / p)
    have hPi : 0 ≤ ∏ q ∈ s, (1 + w q / q) :=
      prod_nonneg fun q _ => by have := hw q; positivity
    have hdiv : ((t / p : ℕ) : ℝ) ≤ t / p := Nat.cast_div_le
    simp_rw [hterm, sum_add_distrib, hsecond, prod_insert hps]
    calc ∑ d ∈ Icc 1 t, G d + w p * ∑ c ∈ Icc 1 (t / p), G c
        ≤ t * ∏ q ∈ s, (1 + w q / q) + w p * ((t / p : ℝ) * ∏ q ∈ s, (1 + w q / q)) := by
          refine add_le_add h1 (mul_le_mul_of_nonneg_left (h2.trans ?_) (hw p))
          exact mul_le_mul_of_nonneg_right hdiv hPi
      _ = t * ((1 + w p / p) * ∏ q ∈ s, (1 + w q / q)) := by ring

/-- `∑_{n < k + 1} 1 / (n (n - 1)) = 1 - 1/k` (the terms `n = 0, 1` vanish). -/
theorem sum_range_inv_mul_pred (k : ℕ) (hk : 1 ≤ k) :
    ∑ n ∈ range (k + 1), 1 / ((n : ℝ) * (n - 1)) = 1 - 1 / k := by
  induction k, hk using Nat.le_induction with
  | base => simp [sum_range_succ]
  | succ k hk ih =>
    rw [sum_range_succ, ih]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [show (k : ℝ) + 1 - 1 = k by ring]
    field_simp
    ring

/-- The average of `∏_{p ∣ d} (1 - 1/p)⁻¹ = d / φ(d)` over `d ≤ D` is at most `3`. -/
theorem sum_prod_primeFactors_inv_le (D : ℕ) :
    ∑ d ∈ Icc 1 D, ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹ ≤ 3 * D := by
  classical
  set w : ℕ → ℝ := fun p => 1 / ((p - 1 : ℕ) : ℝ) with hw
  have hwnn : ∀ p : ℕ, 0 ≤ w p := fun p => by simp only [hw]; positivity
  have hw1 : ∀ p : ℕ, 1 ≤ p → w p = 1 / ((p : ℝ) - 1) := fun p hp => by
    simp only [hw]; rw [Nat.cast_pred hp]
  have hmain := sum_prod_one_add_le w hwnn (D + 1).primesBelow
    (fun p hp => Nat.prime_of_mem_primesBelow hp) D
  have hlhs : ∑ d ∈ Icc 1 D, ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹ =
      ∑ d ∈ Icc 1 D, ∏ p ∈ (D + 1).primesBelow with p ∣ d, (1 + w p) := by
    refine sum_congr rfl fun d hd => ?_
    rw [mem_Icc] at hd
    have hset : {p ∈ (D + 1).primesBelow | p ∣ d} = d.primeFactors := by
      ext p
      simp only [mem_filter, Nat.mem_primesBelow, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨_, hp⟩, hpd⟩; exact ⟨hp, hpd, by omega⟩
      · rintro ⟨hp, hpd, _⟩
        exact ⟨⟨Nat.lt_succ_of_le ((Nat.le_of_dvd (by omega) hpd).trans hd.2), hp⟩, hpd⟩
    rw [hset]
    refine prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [hw1 p (Nat.prime_of_mem_primeFactors hp).pos]
    have h1 : (p : ℝ) ≠ 0 := by linarith
    have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hprod : ∏ p ∈ (D + 1).primesBelow, (1 + w p / p) ≤ 3 := by
    calc ∏ p ∈ (D + 1).primesBelow, (1 + w p / p)
        ≤ ∏ p ∈ (D + 1).primesBelow, Real.exp (w p / p) :=
          prod_le_prod (fun p _ => by have := hwnn p; positivity)
            fun p _ => by linarith [Real.add_one_le_exp (w p / p)]
      _ = Real.exp (∑ p ∈ (D + 1).primesBelow, w p / p) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.2 ?_
          have hterm : ∀ n : ℕ, w n / n = 1 / ((n : ℝ) * (n - 1)) := fun n => by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simp
            · rw [hw1 n hn, div_div, mul_comm]
          have hnn : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) * (n - 1)) := fun n => by
            rw [← hterm]; have := hwnn n; positivity
          simp_rw [hterm]
          calc ∑ p ∈ (D + 1).primesBelow, 1 / ((p : ℝ) * (p - 1))
              ≤ ∑ n ∈ range (D + 1), 1 / ((n : ℝ) * (n - 1)) :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => hnn n
            _ ≤ 1 := by
                rcases Nat.eq_zero_or_pos D with rfl | hD
                · simp
                · rw [sum_range_inv_mul_pred D hD]
                  have : (0 : ℝ) ≤ 1 / D := by positivity
                  linarith
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  rw [hlhs]
  calc _ ≤ (D : ℝ) * ∏ p ∈ (D + 1).primesBelow, (1 + w p / p) := hmain
    _ ≤ D * 3 := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    _ = 3 * D := mul_comm _ _

end Erdos5
