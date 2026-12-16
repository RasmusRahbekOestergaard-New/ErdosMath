/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.MellinShift
import Young.Hybrid.Prop53Chars

/-!
# The moduli sum of `S_{≤Y}` as a `Z_{c,d}` series (blueprint, Prop. 5.3)

Fix `r_k = r` (with every prime of `r` dividing `k`), the primitive conductor `c = q'*` and the
coprimality modulus `g`. The sum over moduli `q = r q'` with `c ∣ q'` and `(q', g) = 1` of
`w(q/Q) · q'/φ(q')` is `(c/φ(c)) Σ_m zCoef_{c, kg}(m) w(m/X)` with `X = Q/(rc)`
(`sum_moduli_eq_tsum`). This is the series that `mellin_shift_zCont` evaluates.

* `kPart_mul_eq`, `kCompl_mul_eq`: `q = a b` with `a` `k`-smooth and `(b, k) = 1` has
  `r_k = a`, `q' = b`.
* `div_totient_eq_prod`: `n/φ(n) = ∏_{p ∣ n} p/(p - 1)`.
* `mul_zCoef_eq`: `(c/φ(c)) zCoef_{c,d}(m) = cm/φ(cm)` when `(m, d) = 1`.
-/

open Finset

namespace Young.Hybrid

theorem coprime_of_primes_dvd {a b k : ℕ} (ha : ∀ p, p.Prime → p ∣ a → p ∣ k)
    (hb : Nat.Coprime b k) : Nat.Coprime a b :=
  Nat.coprime_of_dvd fun p hp hpa hpb ↦ by
    have := Nat.dvd_gcd hpb (ha p hp hpa)
    rw [hb] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)

theorem kPart_primes (q k : ℕ) : ∀ p, p.Prime → p ∣ kPart q k → p ∣ k :=
  fun _ hp h ↦ prime_dvd_of_dvd_kPart hp h

/-- **`r_k(ab) = a`** for `a` `k`-smooth and `(b, k) = 1`. -/
theorem kPart_mul_eq {a b k : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : ∀ p, p.Prime → p ∣ a → p ∣ k) (hb : Nat.Coprime b k) : kPart (a * b) k = a := by
  have hq : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have e := kPart_mul_kCompl hq k
  apply Nat.dvd_antisymm
  · have h1 : kPart (a * b) k ∣ a * b := ⟨_, e.symm⟩
    exact (coprime_of_primes_dvd (kPart_primes _ k) hb).dvd_of_dvd_mul_right h1
  · have h1 : a ∣ kPart (a * b) k * kCompl (a * b) k := by rw [e]; exact dvd_mul_right a b
    exact (coprime_of_primes_dvd ha (kCompl_coprime _ k)).dvd_of_dvd_mul_right h1

theorem kCompl_mul_eq {a b k : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : ∀ p, p.Prime → p ∣ a → p ∣ k) (hb : Nat.Coprime b k) : kCompl (a * b) k = b := by
  have e := kPart_mul_kCompl (mul_ne_zero ha0 hb0) k
  rw [kPart_mul_eq ha0 hb0 ha hb] at e
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha0) e

/-- **`n/φ(n) = ∏_{p ∣ n} p/(p - 1)`.** -/
theorem div_totient_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (n : ℂ) / (n.totient : ℂ) = ∏ p ∈ n.primeFactors, (p : ℂ) / ((p : ℂ) - 1) := by
  have h := congrArg (fun x : ℕ ↦ (x : ℂ)) (Nat.totient_mul_prod_primeFactors n)
  simp only [Nat.cast_mul, Nat.cast_prod] at h
  have hsub : ∏ p ∈ n.primeFactors, (((p - 1 : ℕ)) : ℂ) = ∏ p ∈ n.primeFactors, ((p : ℂ) - 1) :=
    prod_congr rfl fun p hp ↦ by
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  rw [hsub] at h
  have ht : (n.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)).ne'
  have hp1 : ∏ p ∈ n.primeFactors, ((p : ℂ) - 1) ≠ 0 := prod_ne_zero_iff.2 fun p hp ↦ by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    intro h0
    have : (p : ℂ) = 1 := by linear_combination h0
    norm_cast at this; omega
  rw [prod_div_distrib, div_eq_div_iff ht hp1]
  linear_combination h.symm

theorem zLoc_of_not_dvd {c d p : ℕ} (hpd : ¬ p ∣ d) :
    zLoc c d p = if p ∣ c then 1 else (p : ℂ) / ((p : ℂ) - 1) := by
  unfold zLoc; split_ifs <;> rfl

/-- **`(c/φ(c)) zCoef_{c,d}(m) = cm/φ(cm)`** for `(m, d) = 1`. -/
theorem mul_zCoef_eq {c d m : ℕ} (hc : c ≠ 0) (hm : m ≠ 0) (hmd : Nat.Coprime m d) :
    (c : ℂ) / (c.totient : ℂ) * zCoef c d m = ((c * m : ℕ) : ℂ) / ((c * m).totient : ℂ) := by
  classical
  rw [div_totient_eq_prod hc, div_totient_eq_prod (mul_ne_zero hc hm), zCoef,
    ArithmeticFunction.prodPrimeFactors_apply hm, Nat.primeFactors_mul hc hm,
    ← union_sdiff_self_eq_union, prod_union disjoint_sdiff]
  congr 1
  rw [← prod_filter_mul_prod_filter_not m.primeFactors (· ∣ c)]
  have h1 : ∏ p ∈ m.primeFactors with p ∣ c, zLoc c d p = 1 :=
    prod_eq_one fun p hp ↦ by rw [mem_filter] at hp; simp [zLoc, hp.2]
  rw [h1, one_mul]
  have hset : m.primeFactors.filter (fun p ↦ ¬ p ∣ c) = m.primeFactors \ c.primeFactors := by
    ext p
    simp only [mem_filter, mem_sdiff, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hpm, _⟩, hpc⟩; exact ⟨⟨hp, hpm, hm⟩, fun h ↦ hpc h.2.1⟩
    · rintro ⟨⟨hp, hpm, _⟩, hpc⟩; exact ⟨⟨hp, hpm, hm⟩, fun h ↦ hpc ⟨hp, h, hc⟩⟩
  rw [hset]
  refine prod_congr rfl fun p hp ↦ ?_
  rw [mem_sdiff, Nat.mem_primeFactors, Nat.mem_primeFactors] at hp
  have hpd : ¬ p ∣ d := fun h ↦ hp.1.1.one_lt.ne'
    (Nat.dvd_one.1 (hmd ▸ Nat.dvd_gcd hp.1.2.1 h))
  rw [zLoc_of_not_dvd hpd, if_neg fun h ↦ hp.2 ⟨hp.1.1, h, hc⟩]

theorem zCoef_eq_zero {c d m : ℕ} (hcd : Nat.Coprime c d) (hmd : ¬ Nat.Coprime m d) :
    zCoef c d m = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  obtain ⟨p, hp, hpm, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.1 hmd
  rw [zCoef, ArithmeticFunction.prodPrimeFactors_apply hm]
  refine prod_eq_zero (Nat.mem_primeFactors.2 ⟨hp, hpm, hm⟩) ?_
  have hpc : ¬ p ∣ c := fun h ↦ hp.one_lt.ne'
    (Nat.dvd_one.1 (hcd ▸ Nat.dvd_gcd h hpd))
  simp [zLoc, hpc, hpd]

open scoped Classical in
/-- **The moduli sum as a `Z_{c,kg}` series.** For `r` `k`-smooth and `(c, kg) = 1`,
`Σ_{q, r_k = r, c ∣ q', (q', g) = 1} w(q/Q) q'/φ(q') = (c/φ(c)) Σ_m zCoef_{c,kg}(m) w(m/(Q/(rc)))`. -/
theorem sum_moduli_eq_tsum (w : YWeight) {Q : ℝ} (hQ : 0 < Q) {k r c g : ℕ}
    (hr0 : r ≠ 0) (hr : ∀ p, p.Prime → p ∣ r → p ∣ k) (hc0 : c ≠ 0)
    (hcd : Nat.Coprime c (k * g)) :
    ∑ q ∈ moduliW Q, (if kPart q k = r ∧ c ∣ kCompl q k ∧ Nat.Coprime (kCompl q k) g then
        (w.w (q / Q) : ℂ) * ((kCompl q k : ℂ) / ((kCompl q k).totient : ℂ)) else 0) =
      (c : ℂ) / (c.totient : ℂ) * ∑' m : ℕ, zCoef c (k * g) m * w.w (m / (Q / (r * c))) := by
  have hrc : (0 : ℝ) < r * c := by positivity
  have hX : ∀ m : ℕ, (m : ℝ) / (Q / (r * c)) = ((r * c * m : ℕ) : ℝ) / Q := fun m ↦ by
    push_cast; field_simp
  -- the value at `q = r c m`
  have hval : ∀ m : ℕ, m ≠ 0 → Nat.Coprime m (k * g) →
      (if kPart (r * c * m) k = r ∧ c ∣ kCompl (r * c * m) k ∧
          Nat.Coprime (kCompl (r * c * m) k) g then
        (w.w ((r * c * m : ℕ) / Q) : ℂ) *
          ((kCompl (r * c * m) k : ℂ) / ((kCompl (r * c * m) k).totient : ℂ)) else 0) =
        (c : ℂ) / (c.totient : ℂ) * (zCoef c (k * g) m * w.w (m / (Q / (r * c)))) := by
    intro m hm hmd
    have hcm0 : c * m ≠ 0 := mul_ne_zero hc0 hm
    have hcmk : Nat.Coprime (c * m) k :=
      Nat.Coprime.mul_left (Nat.Coprime.coprime_mul_right_right hcd)
        (Nat.Coprime.coprime_mul_right_right hmd)
    have hcmg : Nat.Coprime (c * m) g :=
      Nat.Coprime.mul_left (Nat.Coprime.coprime_mul_left_right hcd)
        (Nat.Coprime.coprime_mul_left_right hmd)
    rw [mul_assoc r c m, kPart_mul_eq hr0 hcm0 hr hcmk, kCompl_mul_eq hr0 hcm0 hr hcmk,
      if_pos ⟨rfl, dvd_mul_right c m, hcmg⟩, ← mul_assoc, hX m, mul_assoc r c m]
    rw [← mul_zCoef_eq hc0 hm hmd]
    ring
  rw [tsum_eq_sum (s := moduliW Q) fun m hm ↦ ?_, mul_sum]
  swap
  · rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    · have hm2 : 2 * Q < m := by
        by_contra h; push Not at h
        exact hm (mem_Icc.2 ⟨hm0, Nat.le_floor h⟩)
      have : (m : ℝ) / (Q / (r * c)) ∉ Set.Ioo (1 / 4 : ℝ) 2 := fun h ↦ by
        have h2 := h.2
        rw [hX, div_lt_iff₀ hQ] at h2
        have : (m : ℝ) ≤ ((r * c * m : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero (mul_ne_zero hr0 hc0))
        linarith
      rw [w_eq_zero_of_notMem w this]; simp
  symm
  refine sum_bij_ne_zero (fun m _ _ ↦ r * c * m) ?_ ?_ ?_ ?_
  · intro m hm hne
    have hm1 := (mem_Icc.1 hm).1
    have hw : w.w (m / (Q / (r * c))) ≠ 0 := fun h ↦ hne (by simp [h])
    have h2 := (w.supp _ hw).2
    rw [hX, div_lt_iff₀ hQ] at h2
    refine mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero hr0 hc0) (by omega)),
      Nat.le_floor (by linarith)⟩
  · intro m₁ _ _ m₂ _ _ h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero hr0 hc0)) h
  · intro q hq hne
    have hq0 : q ≠ 0 := by have := (mem_Icc.1 hq).1; omega
    have hcond : kPart q k = r ∧ c ∣ kCompl q k ∧ Nat.Coprime (kCompl q k) g := by
      by_contra h; exact hne (if_neg h)
    obtain ⟨h1, ⟨m, hm⟩, h3⟩ := hcond
    have hqe : q = r * c * m := by
      rw [← kPart_mul_kCompl hq0 k, h1, hm, mul_assoc]
    have hm0 : m ≠ 0 := by rintro rfl; simp at hqe; omega
    have hmd : Nat.Coprime m (k * g) := by
      have hk' : Nat.Coprime m k :=
        Nat.Coprime.coprime_dvd_left (Dvd.intro_left c hm.symm) (kCompl_coprime q k)
      have hg' : Nat.Coprime m g := Nat.Coprime.coprime_dvd_left (Dvd.intro_left c hm.symm) h3
      exact Nat.Coprime.mul_right hk' hg'
    have hmQ : m ∈ moduliW Q := by
      refine mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hm0, le_trans ?_ (mem_Icc.1 hq).2⟩
      rw [hqe]; exact Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero (mul_ne_zero hr0 hc0))
    refine ⟨m, hmQ, ?_, hqe.symm⟩
    rw [← hval m hm0 hmd, ← hqe]; exact hne
  · intro m _ hne
    have hm0 : m ≠ 0 := by rintro rfl; simp at hne
    have hmd : Nat.Coprime m (k * g) := by
      by_contra h; exact hne (by rw [zCoef_eq_zero hcd h]; simp)
    exact (hval m hm0 hmd).symm

open scoped Classical in
/-- **Prop 5.3 for one `(r_k, q'*, g)`**: the moduli sum is the residue term
`(c/φ(c)) w̃(1) (Q/(rc)) P(1) ν_c(1) δ_{kg}(1)` plus the integral on `Re s = ε`. -/
theorem sum_moduli_eq_shift (w : YWeight) {Q ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {k r c g : ℕ} (hk : k ≠ 0) (hg : g ≠ 0) (hr0 : r ≠ 0) (hr : ∀ p, p.Prime → p ∣ r → p ∣ k)
    (hc0 : c ≠ 0) (hcd : Nat.Coprime c (k * g)) :
    ∑ q ∈ moduliW Q, (if kPart q k = r ∧ c ∣ kCompl q k ∧ Nat.Coprime (kCompl q k) g then
        (w.w (q / Q) : ℂ) * ((kCompl q k : ℂ) / ((kCompl q k).totient : ℂ)) else 0) =
      (c : ℂ) / (c.totient : ℂ) *
        (mellinW w 1 * ((Q / (r * c) : ℝ) : ℂ) * (eProd 1 * nuFac c 1 * deltaFac c (k * g) 1) +
          1 / (2 * Real.pi) * ∫ y : ℝ, mellinW w (ε + y * Complex.I) *
            ((Q / (r * c) : ℝ) : ℂ) ^ (ε + y * Complex.I) * zCont c (k * g) (ε + y * Complex.I)) := by
  rw [sum_moduli_eq_tsum w hQ hr0 hr hc0 hcd]
  congr 1
  have hX : (0 : ℝ) < Q / (r * c) := div_pos hQ (by positivity)
  exact (mellin_shift_zCont w hX hε hε1 hc0 (mul_ne_zero hk hg)).tsum_eq

end Young.Hybrid
