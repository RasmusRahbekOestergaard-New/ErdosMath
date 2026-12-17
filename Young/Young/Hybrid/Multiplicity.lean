/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.QSplit
import Young.Hybrid.Divisor

/-!
# Multiplicity of the outer tuples (Theorem 1.5, stage C: (4.25))

For a fixed modulus `q₁`, the outer tuple `outer q₁ q₂` depends only on the `q₁`-smooth part of
`q₂` (`outer_eq_sp`). So the number of outer tuples met as `q₂` runs over `[1, Q]` is at most
the number of `q₁`-smooth `g ≤ Q`, which is `≪_ε (q₁ Q)^ε` by Rankin's trick
(`card_smooth_le`): `#{g ≤ Q} ≤ Q^ε Σ_{g | q₁^Q} g^{-ε} = Q^ε ∏_{p | q₁} Σ_e p^{-eε}`.
-/

open Finset Real

namespace Young.Hybrid

/-! ### Rankin's trick -/

/-- `d ↦ d^{-ε}` as a multiplicative arithmetic function. -/
noncomputable def rpowNeg (ε : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d ↦ if d = 0 then 0 else (d : ℝ) ^ (-ε), by simp⟩

theorem rpowNeg_apply {ε : ℝ} {d : ℕ} (hd : d ≠ 0) : rpowNeg ε d = (d : ℝ) ^ (-ε) := by
  simp [rpowNeg, hd]

theorem isMultiplicative_rpowNeg (ε : ℝ) : (rpowNeg ε).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [rpowNeg], fun {m n} hm hn _ ↦ ?_⟩
  rw [rpowNeg_apply hm, rpowNeg_apply hn, rpowNeg_apply (mul_ne_zero hm hn), Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-- `Σ_{d | m} d^{-ε} = ∏_{p^k ∥ m} Σ_{e ≤ k} p^{-eε}`. -/
theorem sum_divisors_rpowNeg {ε : ℝ} {m : ℕ} (hm : m ≠ 0) :
    ∑ d ∈ m.divisors, (d : ℝ) ^ (-ε) =
      ∏ p ∈ m.primeFactors, ∑ e ∈ range (m.factorization p + 1), ((p : ℝ) ^ (-ε)) ^ e := by
  have hF := ((ArithmeticFunction.isMultiplicative_zeta.natCast (R := ℝ)).mul
    (isMultiplicative_rpowNeg ε)).multiplicative_factorization _ hm
  rw [ArithmeticFunction.coe_zeta_mul_apply, Finsupp.prod, Nat.support_factorization] at hF
  have e1 : ∑ d ∈ m.divisors, (d : ℝ) ^ (-ε) = ∑ d ∈ m.divisors, rpowNeg ε d :=
    sum_congr rfl fun d hd ↦ (rpowNeg_apply (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))).symm
  rw [e1, hF]
  refine prod_congr rfl fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [ArithmeticFunction.coe_zeta_mul_apply, Nat.divisors_prime_pow hpp, sum_map]
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [rpowNeg_apply (pow_ne_zero _ hpp.ne_zero), Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _),
    mul_comm]

theorem geom_le_inv {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    ∑ e ∈ range n, x ^ e ≤ 1 / (1 - x) := by
  rw [geom_sum_eq h1.ne]
  have e : (x ^ n - 1) / (x - 1) = (1 - x ^ n) / (1 - x) := by
    rw [← neg_sub, ← neg_sub 1 x, neg_div_neg_eq]
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 n]) (by linarith)

/-- The local factor: `Σ_{e < n} p^{-eε} ≤ c_p · (p^v)^ε` for `v ≥ 1`. -/
theorem local_geom_le {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) {v : ℕ} (hv : 1 ≤ v) (n : ℕ) :
    ∑ e ∈ range n, ((p : ℝ) ^ (-ε)) ^ e ≤
      (if (2 : ℝ) ≤ (p : ℝ) ^ ε then 1 else 1 / (1 - (2 : ℝ) ^ (-ε))) *
        ((p : ℝ) ^ v) ^ ε := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hx0 : 0 ≤ (p : ℝ) ^ (-ε) := by positivity
  have hpe : 1 < (p : ℝ) ^ ε := Real.one_lt_rpow (by linarith) hε
  have hx1 : (p : ℝ) ^ (-ε) < 1 := by
    rw [Real.rpow_neg hp0.le]; exact inv_lt_one_of_one_lt₀ hpe
  have hpv : (p : ℝ) ^ ε ≤ ((p : ℝ) ^ v) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith [show (1 : ℝ) ≤ v by exact_mod_cast hv])
  have hpv1 : 1 ≤ ((p : ℝ) ^ v) ^ ε := le_trans hpe.le hpv
  refine (geom_le_inv hx0 hx1 n).trans ?_
  split_ifs with h
  · have : 1 / (1 - (p : ℝ) ^ (-ε)) ≤ 2 := by
      rw [div_le_iff₀ (by linarith), Real.rpow_neg hp0.le]
      have : ((p : ℝ) ^ ε)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num), one_div, inv_inv]; exact h
      linarith
    linarith
  · have h2 : (2 : ℝ) ^ (-ε) < 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hε)
    have hle : (p : ℝ) ^ (-ε) ≤ (2 : ℝ) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    have : 1 / (1 - (p : ℝ) ^ (-ε)) ≤ 1 / (1 - (2 : ℝ) ^ (-ε)) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hc : 0 ≤ 1 / (1 - (2 : ℝ) ^ (-ε)) := by
      have : 0 < 1 - (2 : ℝ) ^ (-ε) := by linarith
      positivity
    nlinarith

/-- **Smooth numbers are rare**: `#{g ≤ Q : g is n-smooth} ≤ C (n Q)^ε`. -/
theorem card_smooth_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n Q : ℕ, n ≠ 0 →
      (#((Icc 1 Q).filter fun g ↦ g.primeFactors ⊆ n.primeFactors) : ℝ) ≤
        C * (n : ℝ) ^ ε * (Q : ℝ) ^ ε := by
  set c : ℝ := 1 / (1 - (2 : ℝ) ^ (-ε)) with hc
  have h2 : (2 : ℝ) ^ (-ε) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hε)
  have h20 : 0 < (2 : ℝ) ^ (-ε) := by positivity
  have hc1 : 1 ≤ c := by
    rw [hc, le_div_iff₀ (by linarith)]; linarith
  set B : ℕ := ⌊(2 : ℝ) ^ (1 / ε)⌋₊ with hB
  refine ⟨c ^ (B + 1), one_le_pow₀ hc1, fun n Q hn ↦ ?_⟩
  set S := (Icc 1 Q).filter fun g ↦ g.primeFactors ⊆ n.primeFactors with hS
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · have : S = ∅ := by rw [hS]; simp
    rw [this, card_empty, Nat.cast_zero]; positivity
  have hQ0 : Q ≠ 0 := hQ.ne'
  have hnQ : n ^ Q ≠ 0 := pow_ne_zero _ hn
  -- (a) Rankin
  have ha : (#S : ℝ) ≤ (Q : ℝ) ^ ε * ∑ g ∈ S, (g : ℝ) ^ (-ε) := by
    rw [card_eq_sum_ones, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun g hg ↦ ?_
    rw [hS, mem_filter, mem_Icc] at hg
    have hg0 : (0 : ℝ) < g := by exact_mod_cast hg.1.1
    have hgQ : (g : ℝ) ≤ Q := by exact_mod_cast hg.1.2
    rw [Nat.cast_one, Real.rpow_neg hg0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      one_mul]
    exact Real.rpow_le_rpow hg0.le hgQ hε.le
  -- (b) every smooth `g ≤ Q` divides `n^Q`
  have hb : S ⊆ (n ^ Q).divisors := by
    intro g hg
    rw [hS, mem_filter, mem_Icc] at hg
    have hg0 : g ≠ 0 := by omega
    rw [Nat.mem_divisors]
    refine ⟨(Nat.factorization_le_iff_dvd hg0 hnQ).1 fun p ↦ ?_, hnQ⟩
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ g.primeFactors
    · have hpn := hg.2 hp
      have h1 : 1 ≤ n.factorization p := by
        rw [Nat.mem_primeFactors] at hpn
        exact (hpn.1.dvd_iff_one_le_factorization hn).1 hpn.2.1
      have h2 : g.factorization p ≤ Q := by
        have hpp := Nat.prime_of_mem_primeFactors hp
        have := Nat.lt_pow_self (n := g.factorization p) hpp.one_lt
        have := Nat.ordProj_le p hg0
        omega
      nlinarith
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
      rw [hp]; exact Nat.zero_le _
  have hc' : ∑ g ∈ S, (g : ℝ) ^ (-ε) ≤ ∑ d ∈ (n ^ Q).divisors, (d : ℝ) ^ (-ε) :=
    sum_le_sum_of_subset_of_nonneg hb fun _ _ _ ↦ by positivity
  rw [sum_divisors_rpowNeg hnQ, Nat.primeFactors_pow _ hQ0] at hc'
  -- (e) the local factors
  set f : ℕ → ℝ := fun p ↦ if (2 : ℝ) ≤ (p : ℝ) ^ ε then 1 else c with hf
  have hf1 : ∀ p, 1 ≤ f p := fun p ↦ by simp only [hf]; split_ifs <;> linarith
  have he : ∏ p ∈ n.primeFactors, ∑ e ∈ range ((n ^ Q).factorization p + 1),
      ((p : ℝ) ^ (-ε)) ^ e ≤ ∏ p ∈ n.primeFactors, f p * ((p : ℝ) ^ n.factorization p) ^ ε := by
    refine prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h1 : 1 ≤ n.factorization p := by
      rw [Nat.mem_primeFactors] at hp
      exact (hp.1.dvd_iff_one_le_factorization hn).1 hp.2.1
    exact local_geom_le hε hpp h1 _
  have hsmall : n.primeFactors.filter (fun p : ℕ ↦ ¬ (2 : ℝ) ≤ (p : ℝ) ^ ε) ⊆ range (B + 1) := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    push Not at hp
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have := rpow_le_rpow (by positivity) hp.2.le (show 0 ≤ 1 / ε by positivity)
    rwa [← rpow_mul hp0, mul_one_div_cancel hε.ne', rpow_one] at this
  have hprodf : ∏ p ∈ n.primeFactors, f p ≤ c ^ (B + 1) := by
    rw [← prod_filter_mul_prod_filter_not n.primeFactors (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ^ ε)]
    have e1 : ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ^ ε), f p = 1 :=
      prod_eq_one fun p hp ↦ by simp only [hf]; rw [if_pos (mem_filter.1 hp).2]
    have e2 : ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ ¬ (2 : ℝ) ≤ (p : ℝ) ^ ε), f p =
        c ^ #(n.primeFactors.filter (fun p : ℕ ↦ ¬ (2 : ℝ) ≤ (p : ℝ) ^ ε)) := by
      rw [← prod_const]
      exact prod_congr rfl fun p hp ↦ by simp only [hf]; rw [if_neg (mem_filter.1 hp).2]
    rw [e1, e2, one_mul]
    refine pow_le_pow_right₀ hc1 ?_
    exact (card_le_card hsmall).trans (by simp)
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
    congr 1
    exact_mod_cast (prod_primeFactors_pow_eq hn).symm
  have hfin : ∏ p ∈ n.primeFactors, f p * ((p : ℝ) ^ n.factorization p) ^ ε ≤
      c ^ (B + 1) * (n : ℝ) ^ ε := by
    rw [prod_mul_distrib, hn']
    exact mul_le_mul_of_nonneg_right hprodf (prod_nonneg fun _ _ ↦ by positivity)
  calc (#S : ℝ) ≤ (Q : ℝ) ^ ε * ∑ g ∈ S, (g : ℝ) ^ (-ε) := ha
    _ ≤ (Q : ℝ) ^ ε * (c ^ (B + 1) * (n : ℝ) ^ ε) := by
        gcongr; exact hc'.trans (he.trans hfin)
    _ = c ^ (B + 1) * (n : ℝ) ^ ε * (Q : ℝ) ^ ε := by ring

/-! ### The outer tuple depends only on smooth parts -/

/-- The `n`-smooth part of `m`: the primes of `m` that divide `n`. -/
noncomputable def sp (n m : ℕ) : ℕ := fpart m fun p ↦ 0 < n.factorization p

theorem fac_sp (n m p : ℕ) :
    (sp n m).factorization p = if 0 < n.factorization p then m.factorization p else 0 := by
  unfold sp; convert factorization_fpart _ _ p

theorem sp_ne_zero (n m : ℕ) : sp n m ≠ 0 := fpart_ne_zero _ _

theorem sp_dvd (n : ℕ) {m : ℕ} (hm : m ≠ 0) : sp n m ∣ m := by
  rw [← Nat.factorization_le_iff_dvd (sp_ne_zero _ _) hm]
  intro p; rw [fac_sp]; split_ifs <;> omega

theorem primeFactors_sp_subset (n m : ℕ) : (sp n m).primeFactors ⊆ n.primeFactors := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, fac_sp] at hp
  split_ifs at hp with h
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  · exact absurd rfl hp

theorem outer_eq_sp_right (q₁ q₂ : ℕ) : outer q₁ q₂ = outer q₁ (sp q₁ q₂) := by
  simp only [outer, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine Nat.eq_of_factorization_eq (fpart_ne_zero _ _) (fpart_ne_zero _ _) fun p ↦ ?_
    simp only [fac_qO, fac_qP, fac_qM, fac_qR, fac_sp]
    split_ifs <;> omega

theorem outer_eq_sp_left (q₁ q₂ : ℕ) : outer q₁ q₂ = outer (sp q₂ q₁) q₂ := by
  simp only [outer, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine Nat.eq_of_factorization_eq (fpart_ne_zero _ _) (fpart_ne_zero _ _) fun p ↦ ?_
    simp only [fac_qO, fac_qP, fac_qM, fac_qR, fac_sp]
    split_ifs <;> omega

/-- The `n`-smooth numbers in `[1, Q]`. -/
def smoothSet (n Q : ℕ) : Finset ℕ := (Icc 1 Q).filter fun g ↦ g.primeFactors ⊆ n.primeFactors

theorem sp_mem_smoothSet {n m Q : ℕ} (hm : m ∈ Icc 1 Q) : sp n m ∈ smoothSet n Q := by
  rw [mem_Icc] at hm
  have hm0 : m ≠ 0 := by omega
  rw [smoothSet, mem_filter, mem_Icc]
  exact ⟨⟨Nat.one_le_iff_ne_zero.2 (sp_ne_zero _ _),
    (Nat.le_of_dvd (by omega) (sp_dvd n hm0)).trans hm.2⟩, primeFactors_sp_subset n m⟩

/-- For fixed `q₁`, few outer tuples. -/
theorem card_image_outer_right (q₁ : ℕ) {Q : ℕ} {B : Finset ℕ} (hB : B ⊆ Icc 1 Q) :
    #(B.image (outer q₁)) ≤ #(smoothSet q₁ Q) := by
  refine (card_le_card fun o ho ↦ ?_).trans (card_image_le (s := smoothSet q₁ Q) (f := outer q₁))
  obtain ⟨q₂, hq₂, rfl⟩ := mem_image.1 ho
  exact mem_image.2 ⟨sp q₁ q₂, sp_mem_smoothSet (hB hq₂), (outer_eq_sp_right q₁ q₂).symm⟩

/-- For fixed `q₂`, few outer tuples. -/
theorem card_image_outer_left (q₂ : ℕ) {Q : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 Q) :
    #(A.image fun q₁ ↦ outer q₁ q₂) ≤ #(smoothSet q₂ Q) := by
  refine (card_le_card fun o ho ↦ ?_).trans
    (card_image_le (s := smoothSet q₂ Q) (f := fun q₁ ↦ outer q₁ q₂))
  obtain ⟨q₁, hq₁, rfl⟩ := mem_image.1 ho
  exact mem_image.2 ⟨sp q₂ q₁, sp_mem_smoothSet (hA hq₁), (outer_eq_sp_left q₁ q₂).symm⟩

/-- An admissible inner pair over `o` recovers `o`. -/
theorem outer_of_validInner {A B : Finset ℕ} (hA : 0 ∉ A) (hB : 0 ∉ B)
    {o : ℕ × ℕ × ℕ × ℕ × ℕ} (ho : o ∈ (A ×ˢ B).image fun x ↦ outer x.1 x.2) {x : ℕ × ℕ}
    (hx : validInner A B o x) : outer (x.1 * oX₁ o) (x.2 * oX₂ o) = o := by
  obtain ⟨⟨q₁, q₂⟩, _, rfl⟩ := mem_image.1 ho
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  have hx1 : x.1 ≠ 0 := fun h ↦ hA (by rw [h, zero_mul] at h1; exact h1)
  have hx2 : x.2 ≠ 0 := fun h ↦ hB (by rw [h, zero_mul] at h2; exact h2)
  exact (outer_mul hx1 hx2 h3 h4 h5).1

open scoped Classical in
/-- **(4.25)**: the outer tuples carrying a given `q₁` number `≪_ε (q₁ Q)^ε`. -/
theorem card_outer_fibre_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q q₁ : ℕ) (A B : Finset ℕ), 0 ∉ A → B ⊆ Icc 1 Q → q₁ ≠ 0 →
      (#(((A ×ˢ B).image fun x ↦ outer x.1 x.2).filter fun o ↦
        ∃ x, validInner A B o x ∧ x.1 * oX₁ o = q₁) : ℝ) ≤
          C * (q₁ : ℝ) ^ ε * (Q : ℝ) ^ ε := by
  obtain ⟨C, hC, hCb⟩ := card_smooth_le hε
  refine ⟨C, hC, fun Q q₁ A B hA hB hq₁ ↦ ?_⟩
  have hB0 : 0 ∉ B := fun h ↦ by have := mem_Icc.1 (hB h); omega
  have hsub : (((A ×ˢ B).image fun x ↦ outer x.1 x.2).filter fun o ↦
      ∃ x, validInner A B o x ∧ x.1 * oX₁ o = q₁) ⊆ B.image (outer q₁) := by
    intro o ho
    rw [mem_filter] at ho
    obtain ⟨ho, x, hx, hq⟩ := ho
    have := outer_of_validInner hA hB0 ho hx
    rw [hq] at this
    exact mem_image.2 ⟨x.2 * oX₂ o, hx.2.1, this⟩
  calc (#(((A ×ˢ B).image fun x ↦ outer x.1 x.2).filter fun o ↦
        ∃ x, validInner A B o x ∧ x.1 * oX₁ o = q₁) : ℝ)
      ≤ #(B.image (outer q₁)) := by exact_mod_cast card_le_card hsub
    _ ≤ #(smoothSet q₁ Q) := by exact_mod_cast card_image_outer_right q₁ hB
    _ ≤ C * (q₁ : ℝ) ^ ε * (Q : ℝ) ^ ε := hCb q₁ Q hq₁

end Young.Hybrid
