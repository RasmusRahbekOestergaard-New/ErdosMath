/-
Removing the condition `k ≤ K(d)` from a bilinear sum, and the maximal bilinear large sieve.
-/
import ElliottHalberstam.BilinearSieve
import ElliottHalberstam.CharacterSums

/-!
# Decoupling the variables in a bilinear sum

In the type II sums of Vaughan's identity the two variables are coupled by a condition
`d k ≤ x`, that is `k ≤ K(d)`.  The indicator of `k ≤ K` on `0 ≤ k < P` is expanded in additive
characters mod `P`:

`∑_{k ≤ K} v_k = (1/P) ∑_{t mod P} (∑_{j ≤ K} e(−tj/P)) ∑_{k < P} v_k e(tk/P)` (`sum_range_eq_dft`),

and for `t ≠ 0` the inner geometric sum is `(1 − e(−t(K+1)/P)) / (1 − e(−t/P))`
(`geom_stdAddChar`), in which `K` only enters through a factor of absolute value one.  This gives
the bilinear large sieve with the coupling condition (`bilinear_largeSieve_coupled`), at the cost
of the factor `1 + (2/P) ∑_{t ≠ 0} 1/|1 − e(−t/P)|` (`decoupleConst`), which is of size `log P`.
-/

open Finset

namespace ElliottHalberstam

section additive

variable {P : ℕ} [NeZero P]

/-- Orthogonality: for `k, K < P`,
`∑_{t mod P} (∑_{j ≤ K} e(−tj/P)) e(tk/P)` is `P` if `k ≤ K` and `0` otherwise. -/
theorem sum_stdAddChar_indicator {k K : ℕ} (hk : k < P) (hK : K < P) :
    ∑ t : ZMod P, (∑ j ∈ range (K + 1), ZMod.stdAddChar (-(t * (j : ZMod P)))) *
        ZMod.stdAddChar (t * (k : ZMod P)) = if k ≤ K then (P : ℂ) else 0 := by
  simp_rw [sum_mul]
  rw [sum_comm]
  have h1 : ∀ j ∈ range (K + 1), ∑ t : ZMod P, ZMod.stdAddChar (-(t * (j : ZMod P))) *
      ZMod.stdAddChar (t * (k : ZMod P)) = if k = j then (P : ℂ) else 0 := by
    intro j hj
    have hj' : j < P := by have := mem_range.1 hj; omega
    have h2 : ∀ t : ZMod P, ZMod.stdAddChar (-(t * (j : ZMod P))) *
        ZMod.stdAddChar (t * (k : ZMod P)) =
          ZMod.stdAddChar (((k : ZMod P) - (j : ZMod P)) * t) := fun t ↦ by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    simp_rw [h2]
    rw [sum_stdAddChar_mul]
    have h3 : ((k : ZMod P) - (j : ZMod P) = 0) ↔ k = j := by
      rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff']
      rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hj']
    simp only [h3]
  rw [sum_congr rfl h1, sum_ite_eq]
  simp only [mem_range, Nat.lt_succ_iff]

/-- The sum of `v_k` over `k ≤ K` in terms of the additive twists of the full sum over
`k < P`. -/
theorem sum_range_eq_dft (v : ℕ → ℂ) {K : ℕ} (hK : K < P) :
    ∑ k ∈ range (K + 1), v k =
      ∑ t : ZMod P, ((∑ j ∈ range (K + 1), ZMod.stdAddChar (-(t * (j : ZMod P)))) / P) *
        ∑ k ∈ range P, v k * ZMod.stdAddChar (t * (k : ZMod P)) := by
  have hP : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne P)
  calc ∑ k ∈ range (K + 1), v k
      = ∑ k ∈ range P, v k * ((if k ≤ K then (P : ℂ) else 0) / P) := by
        have : ∀ k, v k * ((if k ≤ K then (P : ℂ) else 0) / P) = if k ≤ K then v k else 0 := by
          intro k; split_ifs <;> simp [hP]
        simp_rw [this]
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext k; simp only [mem_range, mem_filter]; omega
    _ = ∑ k ∈ range P, v k * ((∑ t : ZMod P,
          (∑ j ∈ range (K + 1), ZMod.stdAddChar (-(t * (j : ZMod P)))) *
            ZMod.stdAddChar (t * (k : ZMod P))) / P) :=
        sum_congr rfl fun k hk ↦ by rw [sum_stdAddChar_indicator (mem_range.1 hk) hK]
    _ = _ := by
        have h : ∀ k, v k * ((∑ t : ZMod P,
            (∑ j ∈ range (K + 1), ZMod.stdAddChar (-(t * (j : ZMod P)))) *
              ZMod.stdAddChar (t * (k : ZMod P))) / P) =
            ∑ t : ZMod P, ((∑ j ∈ range (K + 1), ZMod.stdAddChar (-(t * (j : ZMod P)))) / P) *
              (v k * ZMod.stdAddChar (t * (k : ZMod P))) := fun k ↦ by
          rw [sum_div, mul_sum]
          exact sum_congr rfl fun t _ ↦ by ring
        simp_rw [h]
        rw [sum_comm]
        exact sum_congr rfl fun t _ ↦ by rw [mul_sum]

theorem one_sub_stdAddChar_ne_zero {t : ZMod P} (ht : t ≠ 0) :
    (1 : ℂ) - ZMod.stdAddChar (-t) ≠ 0 := by
  intro h
  have h1 : ZMod.stdAddChar (-t) = (1 : ℂ) := (sub_eq_zero.1 h).symm
  have h2 := ZMod.injective_stdAddChar (N := P) (h1.trans (AddChar.map_zero_eq_one _).symm)
  exact ht (neg_eq_zero.1 h2)

/-- The geometric sum `∑_{j ≤ K} e(−tj/P) = (1 − e(−t(K+1)/P)) / (1 − e(−t/P))` for `t ≠ 0`. -/
theorem geom_stdAddChar {t : ZMod P} (ht : t ≠ 0) (K : ℕ) :
    ∑ j ∈ range (K + 1), ZMod.stdAddChar (-(t * (j : ZMod P))) =
      (1 - ZMod.stdAddChar (-(t * ((K + 1 : ℕ) : ZMod P)))) *
        (1 - ZMod.stdAddChar (-t) : ℂ)⁻¹ := by
  have hpow : ∀ j : ℕ, (ZMod.stdAddChar (-(t * (j : ZMod P))) : ℂ) =
      ZMod.stdAddChar (-t) ^ j := fun j ↦ by
    rw [← AddChar.map_nsmul_eq_pow]; congr 1; simp [nsmul_eq_mul]; ring
  simp_rw [hpow]
  rw [eq_mul_inv_iff_mul_eq₀ (one_sub_stdAddChar_ne_zero ht), mul_comm]
  exact mul_neg_geom_sum _ _

/-- The cost of decoupling: `1 + (2/P) ∑_{t ≠ 0} 1/|1 − e(−t/P)|`. -/
noncomputable def decoupleConst (P : ℕ) [NeZero P] : ℝ :=
  1 + 2 * ∑ t ∈ univ.erase (0 : ZMod P), ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P

/-- Decoupling for a single bilinear sum: with `K d < P` for all `d`,
`|∑_d u_d ∑_{k ≤ K(d)} v_k|` is bounded by products of an (additively twisted) sum over `d` and
an additively twisted sum over all `k < P`. -/
theorem norm_coupled_le (u v : ℕ → ℂ) (D : ℕ) (K : ℕ → ℕ) (hK : ∀ d, K d < P) :
    ‖∑ d ∈ range D, u d * ∑ k ∈ range (K d + 1), v k‖ ≤
      ‖∑ d ∈ range D, u d * (((K d + 1 : ℕ) : ℂ) / P)‖ * ‖∑ k ∈ range P, v k‖ +
        ∑ t ∈ univ.erase (0 : ZMod P), ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P *
          (‖∑ d ∈ range D, u d‖ * ‖∑ k ∈ range P, v k * ZMod.stdAddChar (t * (k : ZMod P))‖ +
            ‖∑ d ∈ range D, u d * ZMod.stdAddChar (-(t * ((K d + 1 : ℕ) : ZMod P)))‖ *
              ‖∑ k ∈ range P, v k * ZMod.stdAddChar (t * (k : ZMod P))‖) := by
  set V : ZMod P → ℂ := fun t ↦ ∑ k ∈ range P, v k * ZMod.stdAddChar (t * (k : ZMod P)) with hV
  have hV0 : V 0 = ∑ k ∈ range P, v k := by simp [hV]
  have hexp : ∑ d ∈ range D, u d * ∑ k ∈ range (K d + 1), v k =
      (∑ d ∈ range D, u d * (((K d + 1 : ℕ) : ℂ) / P)) * V 0 +
        ∑ t ∈ univ.erase (0 : ZMod P), ((1 - ZMod.stdAddChar (-t) : ℂ)⁻¹ / P) *
          ((∑ d ∈ range D, u d -
            ∑ d ∈ range D, u d * ZMod.stdAddChar (-(t * ((K d + 1 : ℕ) : ZMod P)))) * V t) := by
    have h1 : ∀ d ∈ range D, u d * ∑ k ∈ range (K d + 1), v k =
        ∑ t : ZMod P, u d * (((∑ j ∈ range (K d + 1),
          ZMod.stdAddChar (-(t * (j : ZMod P)))) / P) * V t) := fun d _ ↦ by
      rw [sum_range_eq_dft v (hK d), mul_sum]
    rw [sum_congr rfl h1, sum_comm, ← add_sum_erase _ _ (mem_univ (0 : ZMod P))]
    congr 1
    · rw [sum_mul]
      refine sum_congr rfl fun d _ ↦ ?_
      simp
      ring
    · refine sum_congr rfl fun t ht ↦ ?_
      have ht0 : t ≠ 0 := (mem_erase.1 ht).1
      simp_rw [geom_stdAddChar ht0]
      rw [← sum_sub_distrib, sum_mul, mul_sum]
      refine sum_congr rfl fun d _ ↦ ?_
      ring
  rw [hexp, ← hV0]
  refine (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun t _ ↦ ?_)
  rw [norm_mul, norm_div, Complex.norm_natCast, norm_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)

omit [NeZero P] in
/-- `∑_{1 ≤ n ≤ N} 1/n ≤ 1 + log N` for `N ≥ 1`. -/
theorem sum_inv_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Ico 1 (N + 1), (1 : ℝ) / n ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Ico_succ_top (by omega)]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 := Real.one_sub_inv_le_log_of_pos (x := ((N : ℝ) + 1) / N) (by positivity)
    rw [Real.log_div (by positivity) hNpos.ne'] at h1
    have h2 : 1 - (((N : ℝ) + 1) / N)⁻¹ = 1 / ((N : ℝ) + 1) := by
      field_simp; ring
    rw [h2] at h1
    push_cast
    linarith

/-- For `0 < n < P`, `1 / (P |1 − e(−n/P)|) ≤ (1/4) (1/n + 1/(P − n))`. -/
theorem inv_one_sub_stdAddChar_le {n : ℕ} (hn0 : 0 < n) (hnP : n < P) :
    ‖(1 - ZMod.stdAddChar (-(n : ZMod P)) : ℂ)⁻¹‖ / P ≤
      1 / 4 * (1 / (n : ℝ) + 1 / ((P - n : ℕ) : ℝ)) := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.2 (NeZero.pos P)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hPn : (0 : ℝ) < ((P - n : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hcast : ((P - n : ℕ) : ℝ) = (P : ℝ) - n := by
    rw [Nat.cast_sub hnP.le]
  have he : (ZMod.stdAddChar (-(n : ZMod P)) : ℂ) = eC (-(n : ℝ) / P) := by
    have h := stdAddChar_eq_eC (q := P) n 1
    simpa using h
  set m : ℝ := min (n : ℝ) ((P : ℝ) - n) with hm
  have hmpos : 0 < m := lt_min hn (by rw [← hcast]; exact hPn)
  -- the distance from `-n/P` to the nearest integer is at least `m / P`
  have hdist : m / P ≤ distInt (-(n : ℝ) / P) := by
    rw [distInt]
    set z : ℤ := round (-(n : ℝ) / P) with hz
    have h1 : -(n : ℝ) / P - z = -((n : ℝ) + z * P) / P := by field_simp; ring
    rw [h1, abs_div, abs_of_pos hP, abs_neg]
    refine div_le_div_of_nonneg_right ?_ hP.le
    rcases le_or_gt 0 z with hz0 | hz0
    · have : (0 : ℝ) ≤ (z : ℝ) * P := mul_nonneg (by exact_mod_cast hz0) hP.le
      rw [abs_of_nonneg (by linarith)]
      exact (min_le_left _ _).trans (by linarith)
    · have hz1 : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hz0
      have : (z : ℝ) * P ≤ -P := by nlinarith
      have hnP' : (n : ℝ) < P := by exact_mod_cast hnP
      rw [abs_of_nonpos (by linarith)]
      exact (min_le_right _ _).trans (by linarith)
  have hnorm : 4 * (m / P) ≤ ‖(1 : ℂ) - eC (-(n : ℝ) / P)‖ := by
    rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left hdist (by norm_num)).trans (four_mul_distInt_le _)
  have hpos : 0 < 4 * (m / P) := by positivity
  rw [he, norm_inv]
  calc ‖(1 : ℂ) - eC (-(n : ℝ) / P)‖⁻¹ / P ≤ (4 * (m / P))⁻¹ / P :=
        div_le_div_of_nonneg_right (inv_anti₀ hpos hnorm) hP.le
    _ = 1 / 4 * (1 / m) := by field_simp
    _ ≤ 1 / 4 * (1 / (n : ℝ) + 1 / ((P - n : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [hcast]
        rcases min_choice (n : ℝ) ((P : ℝ) - n) with h | h
        · rw [hm, h]
          have : 0 ≤ 1 / ((P : ℝ) - n) := by rw [← hcast]; positivity
          linarith
        · rw [hm, h]
          have : 0 ≤ 1 / (n : ℝ) := by positivity
          linarith

/-- The decoupling constant is at most `2 + log P`. -/
theorem decoupleConst_le : decoupleConst P ≤ 2 + Real.log P := by
  have hP1 : 1 ≤ P := NeZero.pos P
  set g : ℕ → ℝ := fun n ↦ if n = 0 then 0 else
    1 / 4 * (1 / (n : ℝ) + 1 / ((P - n : ℕ) : ℝ)) with hg
  have h1 : ∑ t ∈ univ.erase (0 : ZMod P), ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P ≤
      ∑ n ∈ range P, g n := by
    have hE : ∑ t ∈ univ.erase (0 : ZMod P), ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P =
        ∑ t : ZMod P, (if t = 0 then 0 else ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P) := by
      rw [← sum_erase (s := univ) (a := (0 : ZMod P))
        (f := fun t ↦ if t = 0 then 0 else ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P) (by simp)]
      exact sum_congr rfl fun t ht ↦ by rw [if_neg (mem_erase.1 ht).1]
    rw [hE]
    refine le_of_eq_of_le (sum_range_zmod (fun t : ZMod P ↦
      if t = 0 then 0 else ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P)).symm ?_
    refine sum_le_sum fun n hn ↦ ?_
    have hnP : n < P := mem_range.1 hn
    by_cases hn0 : n = 0
    · simp [hn0, hg]
    · have hne : (n : ZMod P) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun hdvd ↦ absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      rw [if_neg hne, hg]
      simp only [if_neg hn0]
      exact inv_one_sub_stdAddChar_le (by omega) hnP
  have h2 : ∑ n ∈ range P, g n =
      1 / 4 * (∑ n ∈ Ico 1 P, (1 : ℝ) / n + ∑ n ∈ Ico 1 P, (1 : ℝ) / ((P - n : ℕ) : ℝ)) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < P), ← sum_add_distrib, mul_sum]
    have : g 0 = 0 := by simp [hg]
    rw [this, zero_add]
    refine sum_congr rfl fun n hn ↦ ?_
    have : n ≠ 0 := by have := (mem_Ico.1 hn).1; omega
    simp only [hg, if_neg this]
  have h3 : ∑ n ∈ Ico 1 P, (1 : ℝ) / ((P - n : ℕ) : ℝ) = ∑ n ∈ Ico 1 P, (1 : ℝ) / n := by
    have h := sum_Ico_reflect (fun j : ℕ ↦ (1 : ℝ) / (j : ℝ)) 1 (m := P) (n := P) (by omega)
    rw [h]
    congr 2; omega
  have h4 : ∑ n ∈ Ico 1 P, (1 : ℝ) / n ≤ 1 + Real.log P :=
    (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (Nat.le_succ P))
      fun _ _ _ ↦ by positivity).trans (sum_inv_le_one_add_log hP1)
  rw [decoupleConst]
  rw [h2, h3] at h1
  linarith

end additive

/-- Interchanging a sum over `t` with a weighted double sum over `q` and `χ`. -/
theorem sum_weighted_comm {T : Type*} (S : Finset ℕ) (T' : Finset T) (w : ℕ → ℝ) (c : T → ℝ)
    {β : ℕ → Type*} (s : ∀ q, Finset (β q)) (g : T → ∀ q, β q → ℝ) :
    ∑ q ∈ S, w q * ∑ χ ∈ s q, ∑ t ∈ T', c t * g t q χ =
      ∑ t ∈ T', c t * ∑ q ∈ S, w q * ∑ χ ∈ s q, g t q χ := by
  calc ∑ q ∈ S, w q * ∑ χ ∈ s q, ∑ t ∈ T', c t * g t q χ
      = ∑ q ∈ S, ∑ t ∈ T', c t * (w q * ∑ χ ∈ s q, g t q χ) := by
        refine sum_congr rfl fun q _ ↦ ?_
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun t _ ↦ ?_
        rw [← mul_sum]; ring
    _ = ∑ t ∈ T', ∑ q ∈ S, c t * (w q * ∑ χ ∈ s q, g t q χ) := sum_comm
    _ = _ := sum_congr rfl fun t _ ↦ by rw [mul_sum]

open scoped Classical in
/-- The bilinear large sieve with natural-number arguments, for coefficients dominated by `a`
and `b`. -/
theorem bilinear_largeSieve_dominated {Q : ℕ} (hQ : 1 ≤ Q) (D P : ℕ) (a b a' b' : ℕ → ℂ)
    (ha : ∀ d, ‖a' d‖ ≤ ‖a d‖) (hb : ∀ k, ‖b' k‖ ≤ ‖b k‖) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ d ∈ range D, a' d * χ (d : ZMod q)‖ * ‖∑ k ∈ range P, b' k * χ (k : ZMod q)‖ ≤
      √(4 * D + 5 * (Q : ℝ) ^ 2 + 4) * √(4 * P + 5 * (Q : ℝ) ^ 2 + 4) *
        (√(∑ d ∈ range D, ‖a d‖ ^ 2) * √(∑ k ∈ range P, ‖b k‖ ^ 2)) := by
  have h := bilinear_largeSieve_characters hQ 0 0 D P a' b'
  simp only [zero_add, Int.cast_natCast] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine mul_le_mul (Real.sqrt_le_sqrt (sum_le_sum fun d _ ↦ ?_))
    (Real.sqrt_le_sqrt (sum_le_sum fun k _ ↦ ?_)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact pow_le_pow_left₀ (norm_nonneg _) (ha d) 2
  · exact pow_le_pow_left₀ (norm_nonneg _) (hb k) 2

open scoped Classical in
/-- **The bilinear large sieve with coupled variables.**  For `K d < P`,
`∑_{q ≤ Q} (q/φ(q)) ∑*_χ |∑_{d < D} a_d χ(d) ∑_{k ≤ K(d)} b_k χ(k)|`
`  ≤ decoupleConst P · √(4D + 5Q² + 4) · √(4P + 5Q² + 4) · ‖a‖₂ ‖b‖₂`. -/
theorem bilinear_largeSieve_coupled {Q : ℕ} (hQ : 1 ≤ Q) (D P : ℕ) [NeZero P] (a b : ℕ → ℂ)
    (K : ℕ → ℕ) (hK : ∀ d, K d < P) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ d ∈ range D, a d * χ (d : ZMod q) *
            ∑ k ∈ range (K d + 1), b k * χ (k : ZMod q)‖ ≤
      decoupleConst P * (√(4 * D + 5 * (Q : ℝ) ^ 2 + 4) * √(4 * P + 5 * (Q : ℝ) ^ 2 + 4) *
        (√(∑ d ∈ range D, ‖a d‖ ^ 2) * √(∑ k ∈ range P, ‖b k‖ ^ 2))) := by
  set L : ℝ := √(4 * D + 5 * (Q : ℝ) ^ 2 + 4) * √(4 * P + 5 * (Q : ℝ) ^ 2 + 4) *
    (√(∑ d ∈ range D, ‖a d‖ ^ 2) * √(∑ k ∈ range P, ‖b k‖ ^ 2)) with hL
  set c : ZMod P → ℝ := fun t ↦ ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P with hc
  have hc0 : ∀ t, 0 ≤ c t := fun t ↦ by positivity
  -- the twisted coefficients
  set a0 : ℕ → ℂ := fun d ↦ a d * (((K d + 1 : ℕ) : ℂ) / P) with ha0
  set at' : ZMod P → ℕ → ℂ := fun t d ↦
    a d * ZMod.stdAddChar (-(t * ((K d + 1 : ℕ) : ZMod P))) with hat
  set bt : ZMod P → ℕ → ℂ := fun t k ↦ b k * ZMod.stdAddChar (t * (k : ZMod P)) with hbt
  set F : (ℕ → ℂ) → (ℕ → ℂ) → ∀ q : ℕ, DirichletCharacter ℂ q → ℝ := fun a' b' q χ ↦
    ‖∑ d ∈ range D, a' d * χ (d : ZMod q)‖ * ‖∑ k ∈ range P, b' k * χ (k : ZMod q)‖ with hF
  have hP : (0 : ℝ) < P := Nat.cast_pos.2 (NeZero.pos P)
  have ha0le : ∀ d, ‖a0 d‖ ≤ ‖a d‖ := fun d ↦ by
    rw [ha0, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    refine mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hP).2 ?_)
    exact_mod_cast hK d
  have hatle : ∀ t d, ‖at' t d‖ ≤ ‖a d‖ := fun t d ↦ by
    rw [hat, norm_mul, norm_stdAddChar, mul_one]
  have hbtle : ∀ t k, ‖bt t k‖ ≤ ‖b k‖ := fun t k ↦ by
    rw [hbt, norm_mul, norm_stdAddChar, mul_one]
  have hG : ∀ a' b' : ℕ → ℂ, (∀ d, ‖a' d‖ ≤ ‖a d‖) → (∀ k, ‖b' k‖ ≤ ‖b k‖) →
      ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, F a' b' q χ ≤ L :=
    fun a' b' h1 h2 ↦ bilinear_largeSieve_dominated hQ D P a b a' b' h1 h2
  -- the bound for one character
  have hχ : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      ‖∑ d ∈ range D, a d * χ (d : ZMod q) * ∑ k ∈ range (K d + 1), b k * χ (k : ZMod q)‖ ≤
        F a0 b q χ + ∑ t ∈ univ.erase (0 : ZMod P),
          c t * (F a (bt t) q χ + F (at' t) (bt t) q χ) := by
    intro q χ
    refine (norm_coupled_le (fun d ↦ a d * χ (d : ZMod q)) (fun k ↦ b k * χ (k : ZMod q))
      D K hK).trans (le_of_eq ?_)
    simp only [hF, ha0, hat, hbt, hc]
    congr 1
    · congr 2
      exact sum_congr rfl fun d _ ↦ by ring
    · refine sum_congr rfl fun t _ ↦ ?_
      congr 2
      · congr 2
        exact sum_congr rfl fun k _ ↦ by ring
      · congr 1
        · congr 1
          exact sum_congr rfl fun d _ ↦ by ring
        · congr 1
          exact sum_congr rfl fun k _ ↦ by ring
  calc ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ d ∈ range D, a d * χ (d : ZMod q) *
            ∑ k ∈ range (K d + 1), b k * χ (k : ZMod q)‖
      ≤ ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
          ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
            (F a0 b q χ + ∑ t ∈ univ.erase (0 : ZMod P),
              c t * (F a (bt t) q χ + F (at' t) (bt t) q χ)) :=
        sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
          (sum_le_sum fun χ _ ↦ hχ q χ) (by positivity)
    _ = ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
            ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, F a0 b q χ +
          ∑ t ∈ univ.erase (0 : ZMod P), c t *
            ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
              ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
                (F a (bt t) q χ + F (at' t) (bt t) q χ) := by
        rw [← sum_weighted_comm (Icc 1 Q) (univ.erase (0 : ZMod P))
          (fun q ↦ (q : ℝ) / q.totient) c
          (fun q ↦ (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive))
          (fun t q χ ↦ F a (bt t) q χ + F (at' t) (bt t) q χ), ← sum_add_distrib]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [← mul_add, ← sum_add_distrib]
    _ ≤ L + ∑ t ∈ univ.erase (0 : ZMod P), c t * (L + L) := by
        refine add_le_add (hG a0 b ha0le fun _ ↦ le_rfl) (sum_le_sum fun t _ ↦ ?_)
        refine mul_le_mul_of_nonneg_left ?_ (hc0 t)
        simp_rw [sum_add_distrib, mul_add]
        rw [sum_add_distrib]
        exact add_le_add (hG a (bt t) (fun _ ↦ le_rfl) (hbtle t))
          (hG (at' t) (bt t) (hatle t) (hbtle t))
    _ = decoupleConst P * L := by
        rw [decoupleConst, ← sum_mul]
        ring

end ElliottHalberstam
