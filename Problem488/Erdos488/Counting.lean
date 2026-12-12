import Erdos488.Smooth

/-!
# Exact counting: Steps 1–3 of the note

For `T ≥ 1` let `n = 67T - 1` and `A` be the smooth numbers in `(T, n]`, and `B` the positive
multiples of elements of `A`.

* `card_B_le_n`: below `n`, `B` is exactly `A` (Step 1).
* `exists_dvd_window`: every smooth `u > T` has a divisor in `(T, 61T]`, hence in `A` (Step 2).
* `card_B_le_m_ge`: for the explicit `m = (n+1)·P·∏ u`, `|B ∩ [1,m]| ≥ m·W·Σ_{u ∈ U} 1/u`, where
  `U` is any finite set of smooth numbers above `T`, `P` is the product of the primes below 62 and
  `W = ∏ (1 - 1/p)`. This replaces the natural density of Step 3 by an exact count; only a lower
  bound is needed.
-/

open Finset

open scoped Classical

namespace Erdos488

/-- The product of the 18 primes below 62. -/
def Pr : ℕ := ∏ p ∈ Nat.primesBelow 62, p

/-- `W = ∏_{p ≤ 61} (1 - 1/p)`. -/
noncomputable def W : ℝ := ∏ p ∈ Nat.primesBelow 62, (1 - 1 / (p : ℝ))

lemma primesBelow_62 : Nat.primesBelow 62 =
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} := by
  decide

lemma Pr_pos : 0 < Pr := prod_pos fun _ hp => (Nat.mem_primesBelow.1 hp).2.pos

lemma W_eq : W = 770527199232000 / 5855632691117327 := by
  rw [W, primesBelow_62]
  norm_num [prod_insert]

lemma W_pos : 0 < W := by rw [W_eq]; norm_num

lemma W_lower : (0.1315 : ℝ) ≤ W := by rw [W_eq]; norm_num

lemma W_le_one : W ≤ 1 := by rw [W_eq]; norm_num

/-- `φ(P) = P·W`. -/
lemma totient_Pr : (Nat.totient Pr : ℝ) = Pr * W := by
  have hpf : Pr.primeFactors = Nat.primesBelow 62 :=
    Nat.primeFactors_prod fun p hp => (Nat.mem_primesBelow.1 hp).2
  have h := Nat.totient_mul_prod_primeFactors Pr
  rw [hpf] at h
  have h' : (Nat.totient Pr : ℝ) * Pr = Pr * ∏ p ∈ Nat.primesBelow 62, ((p : ℝ) - 1) := by
    have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at this
    have e1 : (∏ i ∈ Nat.primesBelow 62, (i : ℝ)) = Pr := by rw [Pr, Nat.cast_prod]
    have e2 : ∏ i ∈ Nat.primesBelow 62, ((i - 1 : ℕ) : ℝ) =
        ∏ p ∈ Nat.primesBelow 62, ((p : ℝ) - 1) := by
      refine prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (Nat.mem_primesBelow.1 hp).2.one_le, Nat.cast_one]
    rw [e1, e2] at this
    exact this
  have hW : W * Pr = ∏ p ∈ Nat.primesBelow 62, ((p : ℝ) - 1) := by
    rw [W, Pr, Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.mem_primesBelow.1 hp).2.ne_zero
    field_simp
  have hP : (Pr : ℝ) ≠ 0 := by exact_mod_cast Pr_pos.ne'
  apply mul_right_cancel₀ hP
  rw [h', ← hW]
  ring

/-- Counting integers coprime to `a` in `c` consecutive blocks of length `a`. -/
lemma card_coprime_Ico (a n c : ℕ) : #{x ∈ Ico n (n + a * c) | a.Coprime x} = c * Nat.totient a := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 : n + a * (c + 1) = n + a * c + a := by ring
    rw [h1, ← Ico_union_Ico_eq_Ico (by omega : n ≤ n + a * c) (by omega), filter_union,
      card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)), ih,
      Nat.filter_coprime_Ico_eq_totient]
    ring

lemma coprime_of_mem_S {u j : ℕ} (hu : u ∈ S) (hj : Pr.Coprime j) : u.Coprime j := by
  apply Nat.coprime_of_dvd
  intro q hq hqu hqj
  have hqP : q ∣ Pr :=
    dvd_prod_of_mem _ (Nat.mem_primesBelow.2 ⟨prime_lt_of_mem_S hu hq hqu, hq⟩)
  exact hq.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hj hqP hqj)

/-- `Su u c = {u·j : 1 ≤ j ≤ P·c, gcd(j, P) = 1}`: the integers up to `u·P·c` whose 61-smooth
part is exactly `u`. -/
noncomputable def Su (u c : ℕ) : Finset ℕ := ({j ∈ Ico 1 (1 + Pr * c) | Pr.Coprime j}).image (u * ·)

lemma card_Su {u : ℕ} (hu : 0 < u) (c : ℕ) : #(Su u c) = c * Nat.totient Pr := by
  rw [Su, card_image_of_injective _ (mul_right_injective₀ hu.ne'), card_coprime_Ico]

lemma disjoint_Su {u u' : ℕ} (hu : u ∈ S) (hu' : u' ∈ S) (h : u ≠ u') (c c' : ℕ) :
    Disjoint (Su u c) (Su u' c') := by
  rw [disjoint_left]
  intro k hk hk'
  simp only [Su, mem_image, mem_filter] at hk hk'
  obtain ⟨j, ⟨-, hj⟩, rfl⟩ := hk
  obtain ⟨j', ⟨-, hj'⟩, hjj⟩ := hk'
  apply h
  apply Nat.dvd_antisymm
  · exact (coprime_of_mem_S hu hj').dvd_of_dvd_mul_right ⟨j, hjj⟩
  · exact (coprime_of_mem_S hu' hj).dvd_of_dvd_mul_right ⟨j', hjj.symm⟩

/-- **Step 2.** A smooth `u > T` has a divisor in `(T, 61T]`. -/
lemma exists_dvd_window {u T : ℕ} (hu : u ∈ S) (hT : 1 ≤ T) (hTu : T < u) :
    ∃ d, d ∣ u ∧ T < d ∧ d ≤ 61 * T := by
  have hu0 := pos_of_mem_S hu
  have hne : ({d ∈ u.divisors | T < d}).Nonempty :=
    ⟨u, by simp [Nat.mem_divisors, hTu, hu0.ne']⟩
  have hdmem := min'_mem _ hne
  set d := ({d ∈ u.divisors | T < d}).min' hne with hd
  simp only [mem_filter, Nat.mem_divisors] at hdmem
  obtain ⟨⟨hdu, -⟩, hTd⟩ := hdmem
  refine ⟨d, hdu, hTd, ?_⟩
  have hd1 : d ≠ 1 := by omega
  have hp : d.minFac.Prime := Nat.minFac_prime hd1
  have hpd : d.minFac ∣ d := Nat.minFac_dvd d
  have hp62 : d.minFac < 62 := prime_lt_of_mem_S hu hp (hpd.trans hdu)
  have hq : d / d.minFac ≤ T := by
    by_contra hlt
    push Not at hlt
    have hmem : d / d.minFac ∈ ({d ∈ u.divisors | T < d}) := by
      simp only [mem_filter, Nat.mem_divisors]
      exact ⟨⟨(Nat.div_dvd_of_dvd hpd).trans hdu, hu0.ne'⟩, hlt⟩
    have h1 := min'_le _ _ hmem
    have h2 : d / d.minFac < d := Nat.div_lt_self (by omega) hp.one_lt
    rw [← hd] at h1
    omega
  calc d = d.minFac * (d / d.minFac) := (Nat.mul_div_cancel' hpd).symm
    _ ≤ 61 * T := Nat.mul_le_mul (by omega) hq

/-- **Step 1.** A multiple `k ≤ 67T - 1` of a smooth `a > T` is itself smooth and above `T`. -/
lemma mem_window_of_dvd {T a k : ℕ} (ha : a ∈ S) (hTa : T < a) (hk : 1 ≤ k)
    (hkn : k ≤ 67 * T - 1) (hak : a ∣ k) : k ∈ S ∧ T < k := by
  obtain ⟨t, rfl⟩ := hak
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  have ht : t < 67 := by
    by_contra h
    push Not at h
    have : (T + 1) * 67 ≤ a * t := Nat.mul_le_mul (by omega) h
    omega
  exact ⟨Nat.mul_mem_smoothNumbers ha (mem_S_of_lt_67 ht0 ht),
    lt_of_lt_of_le hTa (Nat.le_mul_of_pos_right a ht0)⟩

section window

variable (T : ℕ)

/-- The set `A`: smooth numbers in `(T, 67T - 1]`. -/
noncomputable def Aset : Finset ℕ := {u ∈ Ioc T (67 * T - 1) | u ∈ S}

/-- The multiples set `B` exactly as in the statement of the problem. -/
def Bset (A : Finset ℕ) : Set ℕ := {n ≥ 1 | ∃ a ∈ A, a ∣ n}

/-- **Step 1.** `|B ∩ [1, n]| = |A|`. -/
lemma card_B_le_n (hT : 1 ≤ T) :
    #{k ∈ Icc 1 (67 * T - 1) | k ∈ Bset (Aset T)} = #(Aset T) := by
  congr 1
  ext k
  simp only [Bset, Aset, mem_filter, mem_Icc, mem_Ioc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hk1, hkn⟩, -, a, ha, hak⟩
    obtain ⟨hkS, hTk⟩ := mem_window_of_dvd ha.2 ha.1.1 hk1 hkn hak
    exact ⟨⟨hTk, hkn⟩, hkS⟩
  · rintro ⟨⟨hTk, hkn⟩, hkS⟩
    refine ⟨⟨by omega, hkn⟩, by omega, k, ?_, dvd_rfl⟩
    exact ⟨⟨hTk, hkn⟩, hkS⟩

/-- The modulus `m = (n + 1)·P·∏_{u ∈ U} u`. -/
def mval (U : Finset ℕ) : ℕ := (67 * T - 1 + 1) * Pr * ∏ u ∈ U, u

lemma lt_mval {U : Finset ℕ} (hU : ∀ u ∈ U, u ∈ S) : 67 * T - 1 < mval T U := by
  have h1 : 0 < ∏ u ∈ U, u := prod_pos fun u hu => pos_of_mem_S (hU u hu)
  have h2 := Pr_pos
  unfold mval
  nlinarith [Nat.mul_le_mul (Nat.mul_le_mul_left (67 * T - 1 + 1) h2) h1]

/-- **Step 3 (lower bound).** For every finite set `U` of smooth numbers above `T`,
`|B ∩ [1, m]| ≥ m·W·Σ_{u ∈ U} 1/u`. -/
lemma card_B_le_m_ge (hT : 1 ≤ T) {U : Finset ℕ} (hU : ∀ u ∈ U, u ∈ S ∧ T < u) :
    (mval T U : ℝ) * W * ∑ u ∈ U, (1 / (u : ℝ)) ≤
      #{k ∈ Icc 1 (mval T U) | k ∈ Bset (Aset T)} := by
  set m := mval T U
  have hdvd : ∀ u ∈ U, u * Pr ∣ m := by
    intro u hu
    have : u * Pr ∣ Pr * ∏ u ∈ U, u :=
      (mul_comm Pr u) ▸ Nat.mul_dvd_mul_left Pr (dvd_prod_of_mem _ hu)
    exact this.trans ⟨67 * T - 1 + 1, by simp only [m, mval]; ring⟩
  let c : ℕ → ℕ := fun u => m / (u * Pr)
  have hsub : U.biUnion (fun u => Su u (c u)) ⊆ {k ∈ Icc 1 m | k ∈ Bset (Aset T)} := by
    intro k hk
    simp only [mem_biUnion, Su, mem_image, mem_filter, mem_Ico] at hk
    obtain ⟨u, hu, j, ⟨⟨hj1, hj2⟩, -⟩, rfl⟩ := hk
    obtain ⟨huS, hTu⟩ := hU u hu
    have hu0 := pos_of_mem_S huS
    have hm : u * (Pr * c u) = m := by
      rw [← mul_assoc]; exact Nat.mul_div_cancel' (hdvd u hu)
    obtain ⟨d, hdu, hTd, hd61⟩ := exists_dvd_window huS hT hTu
    simp only [mem_filter, mem_Icc, Bset, Aset, mem_Ioc, Set.mem_ofPred_eq]
    refine ⟨⟨Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩, Nat.one_le_iff_ne_zero.2 (by positivity),
      d, ⟨⟨hTd, by omega⟩, Nat.mem_smoothNumbers_of_dvd huS hdu⟩, hdu.trans (dvd_mul_right _ _)⟩
    rw [← hm]
    exact Nat.mul_le_mul_left u (by omega)
  have hcard : #(U.biUnion (fun u => Su u (c u))) = ∑ u ∈ U, c u * Nat.totient Pr := by
    rw [card_biUnion]
    · exact sum_congr rfl fun u hu => card_Su (pos_of_mem_S (hU u hu).1) _
    · intro u hu u' hu' huu'
      exact disjoint_Su (hU u hu).1 (hU u' hu').1 huu' _ _
  have hle := card_le_card hsub
  rw [hcard] at hle
  calc (m : ℝ) * W * ∑ u ∈ U, (1 / (u : ℝ)) = ∑ u ∈ U, ((c u * Nat.totient Pr : ℕ) : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun u hu => ?_
        have hu0 : (u : ℝ) ≠ 0 := by exact_mod_cast (pos_of_mem_S (hU u hu).1).ne'
        have hP : (Pr : ℝ) ≠ 0 := by exact_mod_cast Pr_pos.ne'
        rw [Nat.cast_mul, totient_Pr, Nat.cast_div (hdvd u hu) (by push_cast; positivity)]
        push_cast
        field_simp
    _ ≤ _ := by rw [← Nat.cast_sum]; exact_mod_cast hle

end window

end Erdos488
