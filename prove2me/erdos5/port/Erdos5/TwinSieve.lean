import Mathlib
import Erdos5.SieveAux
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Erdos5.Residues
import Erdos5.Averages
import Erdos5.Rho

/-!
# Selberg's upper bound for prime pairs `n, n + d`

For even `d > 0`, the number of `n < x` with `n` and `n + d` both prime is at most

`Y + 1 + Y ^ 4 + x · ∏_{p ∣ d} (1 - 1/p)⁻¹ / (∑_{a ≤ V} 1/a)²`  whenever `V ^ 4 ≤ Y`.

With `Y ≈ x^{1/8}` this is `≪ (d / φ(d)) · x / log² x`, uniformly in `d`: the classical bound of
Brun and Selberg, with a non-optimal constant.  The Selberg sieve itself
(`SelbergSieve.selberg_bound_simple`, `Erdos5.SieveAux.selbergBoundingSum_ge_sum_div`) is taken from the
PrimeNumberTheoremAnd project (Arend Mellendijk's formalisation, Apache 2.0).
-/

open Finset
open scoped ArithmeticFunction.omega

namespace Erdos5

/-- The density function `ν(m) = ρ_d(m) / m`. -/
noncomputable def nu (d : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun m => if m = 0 then 0 else rho d m / m, by simp⟩

theorem nu_apply (d : ℕ) {m : ℕ} (hm : m ≠ 0) : nu d m = rho d m / m := by
  simp [nu, hm]

theorem nu_nonneg (d m : ℕ) : 0 ≤ nu d m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [nu]
  · rw [nu_apply d hm]; exact div_nonneg (rho_pos d m).le (Nat.cast_nonneg _)

theorem nu_completelyMultiplicative (d : ℕ) : Sieve.CompletelyMultiplicative (nu d) := by
  refine ⟨by simp [nu, rho_one], fun a b => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp [nu]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [nu]
  rw [nu_apply d (mul_ne_zero ha hb), nu_apply d ha, nu_apply d hb, rho_mul d ha hb]
  push_cast
  rw [div_mul_div_comm]

theorem nu_prime (d : ℕ) {p : ℕ} (hp : p.Prime) :
    nu d p = (if p ∣ d then 1 else 2) / p := by
  rw [nu_apply d hp.ne_zero, rho_prime d hp]

theorem mul_add_injective (d : ℕ) : Function.Injective fun n : ℕ => n * (n + d) := by
  have hmono : StrictMono fun n : ℕ => n * (n + d) := fun a b hab =>
    Nat.mul_lt_mul_of_lt_of_le hab (by omega) (by omega)
  exact hmono.injective

/-- The sieve problem: sift the numbers `n (n + d)`, `n < x`, by the primes `≤ Y`. -/
noncomputable def twinSieve (d x Y : ℕ) (hd : Even d) (hY : 1 ≤ Y) : SelbergSieve where
  support := (range x).image fun n => n * (n + d)
  prodPrimes := primorial Y
  prodPrimes_squarefree := Sieve.primorial_squarefree Y
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := x
  nu := nu d
  nu_mult := Erdos5.SieveAux.CompletelyMultiplicative.isMultiplicative (nu_completelyMultiplicative d)
  nu_pos_of_prime := fun p hp _ => by
    rw [nu_prime d hp]
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    split_ifs <;> positivity
  nu_lt_one_of_prime := fun p hp _ => by
    rw [nu_prime d hp]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [div_lt_one hp0]
    split_ifs with h
    · exact_mod_cast hp.one_lt
    · have hp2 : p ≠ 2 := fun h2 => h (h2 ▸ hd.two_dvd)
      have : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      exact_mod_cast this
  level := Y
  one_le_level := by exact_mod_cast hY

variable (d x Y : ℕ) (hd : Even d) (hY : 1 ≤ Y)

open Classical in
theorem twinSieve_multSum (m : ℕ) :
    BoundingSieve.multSum (s := (twinSieve d x Y hd hY).toBoundingSieve) m =
      #{n ∈ range x | m ∣ n * (n + d)} := by
  unfold BoundingSieve.multSum
  show ∑ e ∈ (range x).image (fun n => n * (n + d)), (if m ∣ e then (1 : ℝ) else 0) = _
  rw [sum_image fun a _ b _ h => mul_add_injective d h, ← sum_filter, sum_const, nsmul_eq_mul,
    mul_one]

open Classical in
theorem twinSieve_abs_rem_le {m : ℕ} (hm : Squarefree m) :
    |BoundingSieve.rem (s := (twinSieve d x Y hd hY).toBoundingSieve) m| ≤
      2 ^ #m.primeFactors := by
  have h := abs_card_dvd_sub_le d x m hm
  have hnu : (twinSieve d x Y hd hY).nu m = 2 ^ #{p ∈ m.primeFactors | ¬ p ∣ d} / m := by
    show nu d m = _
    rw [nu_apply d hm.ne_zero, rho_of_squarefree d hm]
  have htot : (twinSieve d x Y hd hY).totalMass = x := rfl
  rw [BoundingSieve.rem, twinSieve_multSum, hnu, htot, div_mul_eq_mul_div]
  refine h.trans (pow_le_pow_right₀ (by norm_num) (card_le_card (filter_subset _ _)))

/-- For squarefree `m`, `6 ^ ω(m) ≤ m ^ 3`. -/
theorem six_pow_card_primeFactors_le {m : ℕ} (hm : Squarefree m) :
    (6 : ℝ) ^ #m.primeFactors ≤ (m : ℝ) ^ 3 := by
  have h2 : 2 ^ #m.primeFactors ≤ m := by
    calc 2 ^ #m.primeFactors = ∏ _p ∈ m.primeFactors, 2 := by rw [prod_const]
      _ ≤ ∏ p ∈ m.primeFactors, p :=
          prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ = m := Nat.prod_primeFactors_of_squarefree hm
  have h2' : (2 : ℝ) ^ #m.primeFactors ≤ m := by exact_mod_cast h2
  calc (6 : ℝ) ^ #m.primeFactors ≤ 8 ^ #m.primeFactors :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (2 ^ #m.primeFactors) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h2' 3

theorem twinSieve_errSum_le :
    (∑ m ∈ (twinSieve d x Y hd hY).prodPrimes.divisors,
      if (m : ℝ) ≤ (twinSieve d x Y hd hY).level then
        (3 : ℝ) ^ ω m * |BoundingSieve.rem (s := (twinSieve d x Y hd hY).toBoundingSieve) m|
      else 0) ≤ (Y : ℝ) ^ 4 := by
  classical
  have hlevel : (twinSieve d x Y hd hY).level = Y := rfl
  rw [hlevel, ← sum_filter]
  set F : Finset ℕ := (twinSieve d x Y hd hY).prodPrimes.divisors.filter
    (fun m : ℕ => (m : ℝ) ≤ (Y : ℝ)) with hF
  have hterm : ∀ m : ℕ, m ∈ F →
      (3 : ℝ) ^ ω m * |BoundingSieve.rem (s := (twinSieve d x Y hd hY).toBoundingSieve) m| ≤
        (Y : ℝ) ^ 3 := by
    intro m hm
    rw [hF, mem_filter] at hm
    have hsq : Squarefree m :=
      BoundingSieve.squarefree_of_mem_divisors_prodPrimes
        (s := (twinSieve d x Y hd hY).toBoundingSieve) hm.1
    have hω : ω m = #m.primeFactors := by
      rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]; rfl
    rw [hω]
    calc (3 : ℝ) ^ #m.primeFactors *
          |BoundingSieve.rem (s := (twinSieve d x Y hd hY).toBoundingSieve) m|
        ≤ 3 ^ #m.primeFactors * 2 ^ #m.primeFactors :=
          mul_le_mul_of_nonneg_left (twinSieve_abs_rem_le d x Y hd hY hsq) (by positivity)
      _ = 6 ^ #m.primeFactors := by rw [← mul_pow]; norm_num
      _ ≤ (m : ℝ) ^ 3 := six_pow_card_primeFactors_le hsq
      _ ≤ (Y : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm.2 3
  have hcard : #F ≤ Y := by
    have hsub : F ⊆ Icc 1 Y := by
      intro m hm
      rw [hF, mem_filter] at hm
      rw [mem_Icc]
      exact ⟨Nat.pos_of_mem_divisors hm.1, by exact_mod_cast hm.2⟩
    simpa using card_le_card hsub
  calc _ ≤ #F • (Y : ℝ) ^ 3 := sum_le_card_nsmul _ _ _ hterm
    _ ≤ (Y : ℝ) * (Y : ℝ) ^ 3 := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (Y : ℝ) ^ 4 := by ring

open Classical in
/-- Prime pairs beyond `Y` survive the sieve. -/
theorem card_prime_pairs_le_siftedSum :
    ((#{n ∈ range x | n.Prime ∧ (n + d).Prime} : ℕ) : ℝ) ≤
      Y + 1 + BoundingSieve.siftedSum (s := (twinSieve d x Y hd hY).toBoundingSieve) := by
  have hsift : BoundingSieve.siftedSum (s := (twinSieve d x Y hd hY).toBoundingSieve) =
      #{n ∈ range x | Nat.Coprime (primorial Y) (n * (n + d))} := by
    unfold BoundingSieve.siftedSum
    show ∑ e ∈ (range x).image (fun n => n * (n + d)),
      (if Nat.Coprime (primorial Y) e then (1 : ℝ) else 0) = _
    rw [sum_image fun a _ b _ h => mul_add_injective d h, ← sum_filter, sum_const, nsmul_eq_mul,
      mul_one]
  rw [hsift]
  have hsub : {n ∈ range x | n.Prime ∧ (n + d).Prime} ⊆
      range (Y + 1) ∪ {n ∈ range x | Nat.Coprime (primorial Y) (n * (n + d))} := by
    intro n hn
    rw [mem_filter] at hn
    rw [mem_union, mem_range, mem_filter]
    by_cases hnY : n < Y + 1
    · exact Or.inl hnY
    · refine Or.inr ⟨hn.1, ?_⟩
      have hcop : ∀ q : ℕ, q.Prime → Y < q → Nat.Coprime (primorial Y) q := by
        intro q hq hYq
        rw [Nat.coprime_comm, hq.coprime_iff_not_dvd, Erdos5.SieveAux.prime_dvd_primorial_iff _ _ hq]
        omega
      exact Nat.Coprime.mul_right (hcop n hn.2.1 (by omega)) (hcop _ hn.2.2 (by omega))
  have := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at this
  exact_mod_cast this

open Classical in
/-- Lower bound for the sum of `ν`. -/
theorem sum_nu_ge (hd0 : d ≠ 0) (V W : ℕ) (hVW : V * V ≤ W) :
    (∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2 * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) ≤
      ∑ m ∈ Icc 1 W, nu d m := by
  set A := Icc 1 V with hA
  set B := {b ∈ Icc 1 V | ∀ p ∈ d.primeFactors, ¬ p ∣ b} with hB
  have h1 := prod_mul_sum_inv_le d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) V
  have hH : 0 ≤ ∑ a ∈ A, 1 / (a : ℝ) := sum_nonneg fun _ _ => by positivity
  have hmaps : ∀ ab ∈ A ×ˢ B, ab.1 * ab.2 ∈ Icc 1 W := by
    intro ab hab
    simp only [hA, hB, mem_product, mem_Icc, mem_filter] at hab
    rw [mem_Icc]
    exact ⟨Nat.mul_pos hab.1.1 hab.2.1.1, (Nat.mul_le_mul hab.1.2 hab.2.1.2).trans hVW⟩
  calc (∑ a ∈ A, 1 / (a : ℝ)) ^ 2 * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))
      = (∑ a ∈ A, 1 / (a : ℝ)) *
        ((∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))) * ∑ a ∈ A, 1 / (a : ℝ)) := by ring
    _ ≤ (∑ a ∈ A, 1 / (a : ℝ)) * ∑ b ∈ B, 1 / (b : ℝ) := mul_le_mul_of_nonneg_left h1 hH
    _ = ∑ ab ∈ A ×ˢ B, 1 / ((ab.1 * ab.2 : ℕ) : ℝ) := by
        rw [sum_mul_sum, sum_product]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        push_cast; rw [one_div_mul_one_div]
    _ = ∑ m ∈ Icc 1 W, ∑ ab ∈ A ×ˢ B with ab.1 * ab.2 = m, 1 / ((ab.1 * ab.2 : ℕ) : ℝ) :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ m ∈ Icc 1 W, nu d m := by
        refine sum_le_sum fun m hm => ?_
        have hm0 : m ≠ 0 := by rw [mem_Icc] at hm; omega
        have hcongr : ∑ ab ∈ A ×ˢ B with ab.1 * ab.2 = m, 1 / ((ab.1 * ab.2 : ℕ) : ℝ) =
            #{ab ∈ A ×ˢ B | ab.1 * ab.2 = m} * (1 / (m : ℝ)) := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun ab hab => by rw [(mem_filter.1 hab).2]
        have hcard : #{ab ∈ A ×ˢ B | ab.1 * ab.2 = m} ≤
            #{b ∈ m.divisors | ∀ p ∈ d.primeFactors, ¬ p ∣ b} := by
          refine card_le_card_of_injOn (fun ab => ab.2) ?_ ?_
          · intro ab hab
            simp only [hA, hB, coe_filter, mem_product, mem_Icc, mem_filter, Set.mem_ofPred_eq]
              at hab
            simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq]
            exact ⟨⟨hab.2 ▸ dvd_mul_left _ _, hm0⟩, hab.1.2.2⟩
          · intro ab hab ab' hab' h
            simp only [hA, hB, coe_filter, mem_product, mem_Icc, mem_filter, Set.mem_ofPred_eq]
              at hab hab'
            have h' : ab.2 = ab'.2 := h
            have h2 : ab.1 * ab.2 = ab'.1 * ab.2 := by rw [hab.2, h', hab'.2]
            exact Prod.ext (Nat.eq_of_mul_eq_mul_right hab.1.2.1.1 h2) h'
        rw [hcongr, nu_apply d hm0, div_eq_mul_one_div (rho d m)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact le_trans (by exact_mod_cast hcard) (card_divisors_coprime_le d hd0 m hm0)

include hd hY in
open Classical in
/-- **Selberg's bound for prime pairs.** -/
theorem card_prime_pairs_le (hd0 : d ≠ 0) (V : ℕ) (hV : 1 ≤ V) (hVY : (V * V) ^ 2 ≤ Y) :
    ((#{n ∈ range x | n.Prime ∧ (n + d).Prime} : ℕ) : ℝ) ≤
      Y + 1 + Y ^ 4 +
        x * (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹) / (∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2 := by
  set s := twinSieve d x Y hd hY with hs
  have hbound := SelbergSieve.selberg_bound_simple s
  have herr := twinSieve_errSum_le d x Y hd hY
  have hpairs := card_prime_pairs_le_siftedSum d x Y hd hY
  have hS := Erdos5.SieveAux.selbergBoundingSum_ge_sum_div s
    (fun p hp hpY => (Erdos5.SieveAux.prime_dvd_primorial_iff Y p hp).2 (by
      have : (p : ℝ) ≤ (Y : ℝ) := hpY
      exact_mod_cast this))
    (nu_completelyMultiplicative d) (nu_nonneg d)
    (fun p hp hpP => s.nu_lt_one_of_prime p hp hpP)
  have hW : V * V ≤ ⌊Real.sqrt s.level⌋₊ := by
    refine Nat.le_floor ?_
    refine Real.le_sqrt_of_sq_le ?_
    show ((V * V : ℕ) : ℝ) ^ 2 ≤ (Y : ℝ)
    exact_mod_cast hVY
  have hsum := sum_nu_ge d hd0 V _ hW
  have hH : 0 < ∑ a ∈ Icc 1 V, 1 / (a : ℝ) :=
    sum_pos (fun a ha => by
      have : 0 < a := (mem_Icc.1 ha).1
      positivity) ⟨1, mem_Icc.2 ⟨le_rfl, hV⟩⟩
  have hprod : 0 < ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) :=
    prod_pos fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
  have hlow : 0 < (∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2 *
      ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by positivity
  have hmain : s.totalMass / s.selbergBoundingSum ≤
      x * (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹) / (∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2 := by
    have htot : s.totalMass = x := rfl
    have hH0 := hH.ne'
    have hprod0 := hprod.ne'
    rw [htot]
    calc (x : ℝ) / s.selbergBoundingSum
        ≤ x / ((∑ a ∈ Icc 1 V, 1 / (a : ℝ)) ^ 2 * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlow (hsum.trans hS)
      _ = _ := by rw [prod_inv_distrib]; field_simp
  linarith

end Erdos5
