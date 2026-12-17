/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.MainPair
import Young.Hybrid.GcdParam

/-!
# The key Möbius identity for the main term (blueprint, Section 5.5)

For coprime `g, k` and `D ≠ 0`,
`∑_{d ∣ g} μ(d) ∑_{r₀ ∣ (kg)^∞} [d k r₀ ∣ D] F(d r₀) = ∑_{r ∣ k^∞} [k r ∣ D] F(r)`.
Grouping by `n = d r₀`, the weight of `n` is `∑_{d ∣ (g, n)} μ(d) = [(g, n) = 1]`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid

theorem smooth_of_smooth_coprime {k g n : ℕ} (hs : ∀ p, p.Prime → p ∣ n → p ∣ k * g)
    (hc : Nat.Coprime g n) : ∀ p, p.Prime → p ∣ n → p ∣ k := by
  intro p hp hpn
  rcases (Nat.Prime.dvd_mul hp).1 (hs p hp hpn) with h | h
  · exact h
  · exact absurd (Nat.dvd_gcd h hpn) (by rw [hc]; exact hp.not_dvd_one)

theorem coprime_of_smooth {k g n : ℕ} (hgk : Nat.Coprime g k)
    (hs : ∀ p, p.Prime → p ∣ n → p ∣ k) : Nat.Coprime g n := by
  refine Nat.coprime_of_dvd fun p hp hpg hpn ↦ ?_
  have := Nat.dvd_gcd hpg (hs p hp hpn)
  rw [hgk] at this
  exact hp.not_dvd_one this

open scoped Classical in
/-- **The key identity, in the form used for the main term.** -/
theorem sum_moebius_smooth_kg {k g D B : ℕ} (hk : k ≠ 0) (hg : g ≠ 0) (hD : D ≠ 0)
    (hgk : Nat.Coprime g k) (hDB : D ≤ B) (F : ℕ → ℂ) :
    ∑ d ∈ g.divisors, (μ d : ℂ) * ∑ r₀ ∈ Icc 1 B,
        (if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ d * k * r₀ ∣ D then F (d * r₀) else 0) =
      ∑ r ∈ Icc 1 B, if (∀ p, p.Prime → p ∣ r → p ∣ k) ∧ k * r ∣ D then F r else 0 := by
  set P := (g.divisors ×ˢ Icc 1 B).filter fun x : ℕ × ℕ ↦
    (∀ p, p.Prime → p ∣ x.2 → p ∣ k * g) ∧ x.1 * k * x.2 ∣ D with hP
  set Tn := (Icc 1 B).filter fun n ↦ (∀ p, p.Prime → p ∣ n → p ∣ k * g) ∧ k * n ∣ D with hTn
  have h1 : ∑ d ∈ g.divisors, (μ d : ℂ) * ∑ r₀ ∈ Icc 1 B,
      (if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ d * k * r₀ ∣ D then F (d * r₀) else 0) =
      ∑ x ∈ P, (μ x.1 : ℂ) * F (x.1 * x.2) := by
    rw [hP, sum_filter, sum_product]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> simp
  have hmaps : ∀ x ∈ P, x.1 * x.2 ∈ Tn := by
    intro x hx
    simp only [hP, mem_filter, mem_product, mem_Icc] at hx
    obtain ⟨⟨hd, hr⟩, hs, hdiv⟩ := hx
    have hd0 : x.1 ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    have hkn : k * (x.1 * x.2) ∣ D := by
      have : k * (x.1 * x.2) = x.1 * k * x.2 := by ring
      rw [this]; exact hdiv
    have hn1 : 1 ≤ x.1 * x.2 := Nat.mul_pos (Nat.pos_of_ne_zero hd0) hr.1
    have hnD : x.1 * x.2 ≤ D :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hD) ((Dvd.intro_left k rfl).trans hkn))
    simp only [hTn, mem_filter, mem_Icc]
    refine ⟨⟨hn1, hnD.trans hDB⟩, fun p hp hpn ↦ ?_, hkn⟩
    rcases (Nat.Prime.dvd_mul hp).1 hpn with h | h
    · exact (h.trans (Nat.dvd_of_mem_divisors hd)).trans (Dvd.intro_left k rfl)
    · exact hs p hp h
  rw [h1, ← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ n ∈ Tn, ∑ x ∈ P with x.1 * x.2 = n, (μ x.1 : ℂ) * F (x.1 * x.2) =
      F n * ∑ d ∈ (Nat.gcd g n).divisors, (μ d : ℂ) := by
    intro n hn
    simp only [hTn, mem_filter, mem_Icc] at hn
    obtain ⟨⟨hn1, hnB⟩, hns, hkn⟩ := hn
    rw [mul_sum]
    refine sum_nbij' (fun x ↦ x.1) (fun d ↦ (d, n / d)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [hP, mem_filter, mem_product] at hx
      obtain ⟨⟨⟨hd, -⟩, -⟩, hxn⟩ := hx
      rw [Nat.mem_divisors]
      exact ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors hd) ⟨x.2, hxn.symm⟩,
        Nat.gcd_ne_zero_left hg⟩
    · intro d hd
      rw [Nat.mem_divisors] at hd
      have hdg : d ∣ g := hd.1.trans (Nat.gcd_dvd_left g n)
      have hdn : d ∣ n := hd.1.trans (Nat.gcd_dvd_right g n)
      have hdr : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      simp only [hP, mem_filter, mem_product, Nat.mem_divisors, mem_Icc]
      refine ⟨⟨⟨⟨hdg, hg⟩, ?_, (Nat.div_le_self n d).trans hnB⟩, fun p hp hpn ↦
        hns p hp (hpn.trans (Nat.div_dvd_of_dvd hdn)), ?_⟩, hdr⟩
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd0
      · have : d * k * (n / d) = k * (d * (n / d)) := by ring
        rw [this, hdr]; exact hkn
    · intro x hx
      simp only [hP, mem_filter, mem_product] at hx
      obtain ⟨⟨⟨hd, -⟩, -⟩, hxn⟩ := hx
      have hd0 : 0 < x.1 := Nat.pos_of_mem_divisors hd
      ext
      · rfl
      · simp only
        rw [← hxn, Nat.mul_div_cancel_left _ hd0]
    · intro d _
      rfl
    · intro x hx
      simp only [mem_filter] at hx
      rw [hx.2, mul_comm]
  rw [sum_congr rfl hfib]
  have hfin : ∀ n ∈ Tn, F n * ∑ d ∈ (Nat.gcd g n).divisors, (μ d : ℂ) =
      if Nat.Coprime g n then F n else 0 := by
    intro n _
    rw [sum_moebius_divisors_eq]
    by_cases h : Nat.Coprime g n
    · rw [if_pos h, if_pos h]; simp
    · rw [if_neg h, if_neg h]; simp
  rw [sum_congr rfl hfin, hTn, sum_filter]
  refine sum_congr rfl fun n _ ↦ ?_
  have e1 : ((∀ p, p.Prime → p ∣ n → p ∣ k * g) ∧ k * n ∣ D) ∧ Nat.Coprime g n ↔
      (∀ p, p.Prime → p ∣ n → p ∣ k) ∧ k * n ∣ D :=
    ⟨fun h ↦ ⟨smooth_of_smooth_coprime h.1.1 h.2, h.1.2⟩, fun h ↦
      ⟨⟨fun p hp hpn ↦ (h.1 p hp hpn).trans (Dvd.intro g rfl), h.2⟩, coprime_of_smooth hgk h.1⟩⟩
  rw [← ite_and, if_congr e1 rfl rfl]

theorem indC_eq_dvd {m₁ m₂ ℓ : ℕ} (hc : Nat.Coprime m₁ m₂) (hlt : m₂ < m₁) (hℓ : ℓ ≠ 0) :
    indC m₁ m₂ ℓ = if ℓ ∣ m₁ - m₂ then 1 else 0 := by
  rw [← char_eq_indC hℓ, dvd_sub_detect hc hlt hℓ]

open scoped Classical in
/-- The common shape of all the per-pair weights of the main term, in reduced coordinates:
`∑_{d ∣ g} μ(d) ∑_{r₀ ∣ (kg)^∞} ∑_χ [(c, K) = 1] 1[dkr₀ ∣ m₁ − m₂] χ(m₁)\bar χ(m₂) κ₀(c, K) h(d, r₀, c)`. -/
noncomputable def wGen (B k g m₁ m₂ : ℕ) (h : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ d ∈ g.divisors, (μ d : ℂ) * ∑ r₀ ∈ Icc 1 B, ∑ x ∈ allPrim B,
    if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ Nat.Coprime x.1 (k * g * (m₁ * m₂)) then
      indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) * kap0 x.1 (k * g * (m₁ * m₂)) *
        h d r₀ x.1
    else 0

theorem wGen_sub (B k g m₁ m₂ : ℕ) (h h' : ℕ → ℕ → ℕ → ℂ) :
    wGen B k g m₁ m₂ h - wGen B k g m₁ m₂ h' = wGen B k g m₁ m₂ (fun d r c ↦ h d r c - h' d r c) := by
  unfold wGen
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> ring

/-- The dyadic `V`-weight of `S^{(0)}_∞` at conductor size `n = r₀ c`:
`∑_j ω₀(2D/2^j) [n ≤ 4·2^j/(kQ)]`. -/
noncomputable def hJ (Q : ℝ) (k J D n : ℕ) : ℂ :=
  ∑ j ∈ range (J + 2), if ((n : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
    (omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ) else 0

open scoped Classical in
theorem rMain0_eq (Q : ℝ) (k g d B J m₁ m₂ : ℕ) :
    rMain0 Q k g d B J m₁ m₂ = ∑ r₀ ∈ Icc 1 B, ∑ x ∈ allPrim B,
      if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ Nat.Coprime x.1 (k * g * (m₁ * m₂)) then
        indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) * kap0 x.1 (k * g * (m₁ * m₂)) *
          hJ Q k J (m₁ - m₂) (r₀ * x.1)
      else 0 := by
  unfold rMain0 hJ
  rw [sum_comm]
  refine sum_congr rfl fun r₀ _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  split_ifs with h
  · rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q)
    · rw [if_pos ⟨h.1, h.2, hj⟩, if_pos hj]; ring
    · rw [if_neg (fun h' ↦ hj h'.2.2), if_neg hj, mul_zero]
  · refine sum_eq_zero fun j _ ↦ ?_
    rw [if_neg (fun h' ↦ h ⟨h'.1, h'.2.1⟩)]

open ArithmeticFunction in
theorem aInf_eq_wGen (Q : ℝ) (k B J : ℕ) (x y : ℕ × ℕ) :
    aInf Q k B J x y = wGen B k (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
      (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
      (fun _ r₀ c ↦ hJ Q k J (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
        mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (r₀ * c)) := by
  unfold aInf wGen
  refine sum_congr rfl fun d _ ↦ ?_
  rw [rMain0_eq]

theorem indCond_iff {m₁ m₂ ℓ : ℕ} (hc : Nat.Coprime m₁ m₂) (hlt : m₂ < m₁) (hℓ : ℓ ≠ 0) :
    (Nat.Coprime m₂ ℓ ∧ (m₁ : ZMod ℓ) = m₂) ↔ ℓ ∣ m₁ - m₂ := by
  have h := indC_eq_dvd hc hlt hℓ
  unfold indC at h
  by_cases h1 : Nat.Coprime m₂ ℓ ∧ (m₁ : ZMod ℓ) = m₂
  · rw [if_pos h1] at h
    by_cases h2 : ℓ ∣ m₁ - m₂
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · rw [if_neg h2] at h; exact absurd h one_ne_zero
  · rw [if_neg h1] at h
    by_cases h2 : ℓ ∣ m₁ - m₂
    · rw [if_pos h2] at h; exact absurd h.symm one_ne_zero
    · exact ⟨fun h' ↦ absurd h' h1, fun h' ↦ absurd h' h2⟩

theorem char_mul_conj_eq_one {c g : ℕ} (χ : DirichletCharacter ℂ c) (hgc : Nat.Coprime g c) :
    χ g * conj (χ g) = 1 := by
  have hu : IsUnit (g : ZMod c) := (ZMod.isUnit_iff_coprime g c).2 hgc
  rw [mul_conj, normSq_eq_norm_sq, ← hu.unit_spec, DirichletCharacter.unit_norm_eq_one χ hu.unit]
  simp

theorem kap0_congr {c K K' : ℕ} (h : K.primeFactors = K'.primeFactors) : kap0 c K = kap0 c K' := by
  unfold kap0 deltaFac
  rw [h]

/-- Basic facts on a pair `(x, y)` with `y₁x₂ < x₁y₂`, in reduced coordinates. -/
theorem pair_facts {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    x.1 * y.2 = (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) * mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y ∧
      y.1 * x.2 = (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) *
        mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y ∧
      0 < Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 := by
  obtain ⟨h1, h2⟩ := cross_eq_mul hx hy
  rw [crossGcd_eq hx hy] at h1 h2
  refine ⟨h1, h2, ?_⟩
  rw [← crossGcd_eq hx hy]; exact crossGcd_pos hx hy

theorem orthCond_iff_dvd {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N)
    (hlt : y.1 * x.2 < x.1 * y.2) {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (hg : Nat.Coprime (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) ℓ) :
    orthCond ℓ x y ↔ ℓ ∣ mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y -
      mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y := by
  obtain ⟨h1, h2, hG⟩ := pair_facts hx hy
  set G := Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2
  set m₁ := mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y
  set m₂ := mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y
  have hm : m₂ < m₁ := by
    rw [h1, h2] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
  rw [← indCond_iff (coprime_mOne_mTwo hx hy) hm hℓ]
  unfold orthCond
  rw [h1, h2]
  have hu : IsUnit (G : ZMod ℓ) := (ZMod.isUnit_iff_coprime G ℓ).2 hg
  push_cast
  constructor
  · rintro ⟨hc, he⟩
    exact ⟨Nat.Coprime.coprime_mul_left hc, hu.mul_left_cancel he⟩
  · rintro ⟨hc, he⟩
    exact ⟨Nat.coprime_mul_iff_left.2 ⟨hg, hc⟩, by rw [he]⟩

theorem coprime_gcd_k {x y : ℕ × ℕ} {k : ℕ} (hxk : Nat.Coprime (x.1 * x.2) k) :
    Nat.Coprime (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) k :=
  Nat.Coprime.coprime_dvd_left (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) hxk

open scoped Classical in
/-- **One term of `a_small` in reduced coordinates.** -/
theorem aSmall_term_eq {N Y : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N)
    (hlt : y.1 * x.2 < x.1 * y.2) {k : ℕ} (hk : k ≠ 0) (hxk : Nat.Coprime (x.1 * x.2) k)
    (χ : Σ j : ℕ, DirichletCharacter ℂ j) {r : ℕ} (hr : r ≠ 0) :
    (if smallCond Y k r χ x y then
      kap0 χ.1 (k * (x.1 * x.2 * y.1 * y.2)) *
        ((χ.2 x.1 * conj (χ.2 x.2)) * conj (χ.2 y.1 * conj (χ.2 y.2))) else 0) =
    if ((χ.1 * r : ℕ) : ℝ) ≤ Y ∧ (∀ p, p.Prime → p ∣ r → p ∣ k) ∧
        Nat.Coprime χ.1 (k * (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) *
          (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y * mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)) ∧
        k * r ∣ mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y - mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y
    then kap0 χ.1 (k * (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) *
          (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y * mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)) *
        (χ.2 (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) *
          conj (χ.2 (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)))
    else 0 := by
  obtain ⟨h1, h2, hG⟩ := pair_facts hx hy
  have hgk := coprime_gcd_k (y := y) hxk
  set G := Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2
  set m₁ := mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y
  set m₂ := mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y
  obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
  have hprod : x.1 * x.2 * y.1 * y.2 = G * G * (m₁ * m₂) := by
    rw [show x.1 * x.2 * y.1 * y.2 = (x.1 * y.2) * (y.1 * x.2) by ring, h1, h2]; ring
  have hm1 : m₁ ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; have := Nat.mul_pos hx1 hy2; omega
  have hm2 : m₂ ≠ 0 := by
    intro h; rw [h, mul_zero] at h2; have := Nat.mul_pos hy1 hx2; omega
  have hcop : ∀ c : ℕ, Nat.Coprime c (k * (x.1 * x.2 * y.1 * y.2)) ↔
      Nat.Coprime c (k * G * (m₁ * m₂)) := by
    intro c
    rw [hprod]
    simp only [Nat.coprime_mul_iff_right]
    tauto
  have hkey : smallCond Y k r χ x y ↔ ((χ.1 * r : ℕ) : ℝ) ≤ Y ∧ (∀ p, p.Prime → p ∣ r → p ∣ k) ∧
      Nat.Coprime χ.1 (k * G * (m₁ * m₂)) ∧ k * r ∣ m₁ - m₂ := by
    unfold smallCond
    constructor
    · rintro ⟨hA, hO, hC, hS⟩
      have hgr : Nat.Coprime G (r * k) := Nat.Coprime.mul_right (coprime_of_smooth hgk hS) hgk
      rw [orthCond_iff_dvd hx hy hlt (mul_ne_zero hr hk) hgr, mul_comm] at hO
      exact ⟨hA, hS, (hcop _).1 hC, hO⟩
    · rintro ⟨hA, hS, hC, hO⟩
      have hgr : Nat.Coprime G (r * k) := Nat.Coprime.mul_right (coprime_of_smooth hgk hS) hgk
      refine ⟨hA, ?_, (hcop _).2 hC, hS⟩
      rw [orthCond_iff_dvd hx hy hlt (mul_ne_zero hr hk) hgr, mul_comm]
      exact hO
  rw [if_congr hkey rfl rfl]
  split_ifs with h
  · have hpf : (k * (x.1 * x.2 * y.1 * y.2)).primeFactors = (k * G * (m₁ * m₂)).primeFactors := by
      have hG0 : G ≠ 0 := hG.ne'
      rw [hprod]
      simp only [Nat.primeFactors_mul, hk, hG0, hm1, hm2, mul_ne_zero_iff, ne_eq, not_false_eq_true,
        and_self]
      ext p; simp only [Finset.mem_union]; tauto
    rw [kap0_congr hpf]
    congr 1
    have hGc : Nat.Coprime G χ.1 := by
      have := h.2.2.1
      exact (Nat.Coprime.coprime_dvd_right ((Dvd.intro_left k rfl).trans (Dvd.intro _ rfl)) this).symm
    have e1 : χ.2 x.1 * χ.2 y.2 = χ.2 G * χ.2 m₁ := by rw [← map_mul, ← map_mul]; congr 1; push_cast; exact_mod_cast congrArg (Nat.cast (R := ZMod χ.1)) h1
    have e2 : χ.2 y.1 * χ.2 x.2 = χ.2 G * χ.2 m₂ := by rw [← map_mul, ← map_mul]; congr 1; push_cast; exact_mod_cast congrArg (Nat.cast (R := ZMod χ.1)) h2
    have hu := char_mul_conj_eq_one χ.2 hGc
    calc χ.2 x.1 * conj (χ.2 x.2) * conj (χ.2 y.1 * conj (χ.2 y.2))
        = (χ.2 x.1 * χ.2 y.2) * conj (χ.2 y.1 * χ.2 x.2) := by
          simp only [map_mul, Complex.conj_conj]; ring
      _ = (χ.2 G * conj (χ.2 G)) * (χ.2 m₁ * conj (χ.2 m₂)) := by
          rw [e1, e2, map_mul]; ring
      _ = _ := by rw [hu, one_mul]
  · rfl

open scoped Classical in
/-- **`a_small` in the common form**: by the key identity,
`a_small(x, y) = W[(d, r₀, c) ↦ 1[c d r₀ ≤ Y]]`. -/
theorem aSmall_eq_wGen {N Q Y : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N)
    (hlt : y.1 * x.2 < x.1 * y.2) {k B : ℕ} (hk : k ≠ 0) (hxk : Nat.Coprime (x.1 * x.2) k)
    (hY : Y ≤ 2 * Q) (hB : ⌊2 * Q⌋₊ ≤ B) (hDB : x.1 * y.2 ≤ B) :
    aSmall Q Y k x y = wGen B k (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
      (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
      (fun d r₀ c ↦ if ((c * (d * r₀) : ℕ) : ℝ) ≤ Y then 1 else 0) := by
  obtain ⟨h1, h2, hG⟩ := pair_facts hx hy
  have hgk := coprime_gcd_k (y := y) hxk
  set G := Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 with hGdef
  set m₁ := mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y with hm₁
  set m₂ := mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y with hm₂
  have hm : m₂ < m₁ := by
    rw [h1, h2] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
  have hcm := coprime_mOne_mTwo hx hy
  have hD0 : m₁ - m₂ ≠ 0 := by omega
  have hDB' : m₁ - m₂ ≤ B := by
    have : m₁ ≤ x.1 * y.2 := by rw [h1]; exact Nat.le_mul_of_pos_left _ hG
    omega
  set K := k * G * (m₁ * m₂)
  set Φ : (Σ j : ℕ, DirichletCharacter ℂ j) → ℂ := fun χ ↦
    if Nat.Coprime χ.1 K then
      kap0 χ.1 K * (χ.2 m₁ * conj (χ.2 m₂)) *
        ∑ r ∈ Icc 1 B, if (∀ p, p.Prime → p ∣ r → p ∣ k) ∧ k * r ∣ m₁ - m₂ then
          (if ((χ.1 * r : ℕ) : ℝ) ≤ Y then (1 : ℂ) else 0) else 0
    else 0 with hΦ
  -- the left side
  have hL : aSmall Q Y k x y = ∑ χ ∈ allPrim B, Φ χ := by
    unfold aSmall moduliW
    have e1 : ∀ χ ∈ allPrim ⌊2 * Q⌋₊, ∀ r ∈ Icc 1 ⌊2 * Q⌋₊,
        (if smallCond Y k r χ x y then
          kap0 χ.1 (k * (x.1 * x.2 * y.1 * y.2)) *
            ((χ.2 x.1 * conj (χ.2 x.2)) * conj (χ.2 y.1 * conj (χ.2 y.2))) else 0) =
        if ((χ.1 * r : ℕ) : ℝ) ≤ Y ∧ (∀ p, p.Prime → p ∣ r → p ∣ k) ∧ Nat.Coprime χ.1 K ∧
            k * r ∣ m₁ - m₂ then kap0 χ.1 K * (χ.2 m₁ * conj (χ.2 m₂)) else 0 := by
      intro χ _ r hr
      exact aSmall_term_eq hx hy hlt hk hxk χ (by rw [mem_Icc] at hr; omega)
    rw [sum_congr rfl fun χ hχ ↦ sum_congr rfl fun r hr ↦ e1 χ hχ r hr]
    -- extend the ranges to `B`
    have hsmall : ∀ χ : Σ j : ℕ, DirichletCharacter ℂ j, ∀ r : ℕ, 1 ≤ χ.1 → 1 ≤ r →
        ((χ.1 * r : ℕ) : ℝ) ≤ Y → χ.1 ≤ ⌊2 * Q⌋₊ ∧ r ≤ ⌊2 * Q⌋₊ := by
      intro χ r hc hr h
      have hc' : (1 : ℝ) ≤ χ.1 := by exact_mod_cast hc
      have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
      push_cast at h
      constructor <;> refine Nat.le_floor ?_ <;> nlinarith
    have hsub1 : allPrim ⌊2 * Q⌋₊ ⊆ allPrim B := by
      intro χ hχ; rw [mem_allPrim] at hχ ⊢; exact ⟨⟨hχ.1.1, hχ.1.2.trans hB⟩, hχ.2⟩
    rw [sum_subset hsub1]
    · refine sum_congr rfl fun χ hχ ↦ ?_
      have hc1 := ((mem_allPrim.1 hχ).1).1
      rw [sum_subset (Icc_subset_Icc_right hB)]
      · rw [hΦ]
        simp only
        split_ifs with hC
        · rw [mul_sum]
          refine sum_congr rfl fun r _ ↦ ?_
          by_cases hA : ((χ.1 * r : ℕ) : ℝ) ≤ Y
          · by_cases hS : (∀ p, p.Prime → p ∣ r → p ∣ k) ∧ k * r ∣ m₁ - m₂
            · rw [if_pos (And.intro hA (And.intro hS.1 (And.intro hC hS.2))), if_pos hS, if_pos hA,
                mul_one]
            · rw [if_neg (fun h ↦ hS (And.intro h.2.1 h.2.2.2)), if_neg hS, mul_zero]
          · rw [if_neg (fun h ↦ hA h.1), if_neg hA]; simp
        · refine sum_eq_zero fun r _ ↦ ?_
          rw [if_neg (fun h ↦ hC h.2.2.1)]
      · intro r hr hr'
        rw [if_neg]
        intro h
        rw [mem_Icc] at hr hr'
        exact hr' ⟨hr.1, (hsmall χ r hc1 hr.1 h.1).2⟩
    · intro χ hχ hχ'
      refine sum_eq_zero fun r hr ↦ ?_
      rw [if_neg]
      intro h
      rw [mem_allPrim] at hχ hχ'
      rw [mem_Icc] at hr
      exact hχ' ⟨⟨hχ.1.1, (hsmall χ r hχ.1.1 hr.1 h.1).1⟩, hχ.2⟩
  -- the right side
  have hR : wGen B k G m₁ m₂ (fun d r₀ c ↦ if ((c * (d * r₀) : ℕ) : ℝ) ≤ Y then 1 else 0) =
      ∑ χ ∈ allPrim B, Φ χ := by
    unfold wGen
    simp only [mul_sum]
    conv_lhs => enter [2, d]; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun χ _ ↦ ?_
    rw [hΦ]
    simp only
    split_ifs with hC
    · rw [← sum_moebius_smooth_kg hk hG.ne' hD0 hgk hDB', mul_sum]
      refine sum_congr rfl fun d hd ↦ ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun r₀ hr₀ ↦ ?_
      have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
      have hr0 : r₀ ≠ 0 := by rw [mem_Icc] at hr₀; omega
      rw [indC_eq_dvd hcm hm (mul_ne_zero (mul_ne_zero hd0 hk) hr0)]
      by_cases hS : ∀ p, p.Prime → p ∣ r₀ → p ∣ k * G
      · by_cases hdv : d * k * r₀ ∣ m₁ - m₂
        · rw [if_pos (And.intro hS hC), if_pos hdv, if_pos (And.intro hS hdv)]
          ring
        · rw [if_pos (And.intro hS hC), if_neg hdv,
            if_neg (show ¬((∀ p, p.Prime → p ∣ r₀ → p ∣ k * G) ∧ d * k * r₀ ∣ m₁ - m₂) from
              fun h ↦ hdv h.2)]
          ring
      · rw [if_neg (fun h ↦ hS h.1),
          if_neg (show ¬((∀ p, p.Prime → p ∣ r₀ → p ∣ k * G) ∧ d * k * r₀ ∣ m₁ - m₂) from
            fun h ↦ hS h.1)]
        ring
    · refine sum_eq_zero fun d _ ↦ sum_eq_zero fun r₀ _ ↦ ?_
      rw [if_neg (fun h ↦ hC h.2), mul_zero]
  rw [hL, hR]

/-- The small-`V` weight `∑_{j ≤ J₀+1} ω₀(2D/2^j) [4·2^j/(kQ) < n ≤ Y_c]`
(the part `S^{(0)}_{∞,2}`). -/
noncomputable def hOm (Q : ℝ) (k J₀ D : ℕ) (Yc : ℝ) (n : ℕ) : ℂ :=
  ∑ j ∈ range (J₀ + 2), if 4 * 2 ^ j / (k * Q) < ((n : ℕ) : ℝ) ∧
      ((n : ℕ) : ℝ) ≤ Yc then (omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ) else 0

theorem omega0_dyadic_eq_zero {D : ℝ} {J₀ j : ℕ} (hD : D ≤ 2 ^ J₀) (hj : J₀ + 2 ≤ j) :
    omega0 (2 * D / 2 ^ j) = 0 := by
  refine omega0_eq_zero fun h ↦ ?_
  have h1 := h.1
  have hp : (2 : ℝ) ^ j = 2 ^ J₀ * 4 * 2 ^ (j - (J₀ + 2)) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
  have h4 : (1 : ℝ) ≤ 2 ^ (j - (J₀ + 2)) := one_le_pow₀ (by norm_num)
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  rw [lt_div_iff₀ hpos] at h1
  have : (2 : ℝ) ^ J₀ * 4 ≤ 2 ^ j := by rw [hp]; nlinarith [pow_pos (two_pos (α := ℝ)) J₀]
  nlinarith [pow_pos (two_pos (α := ℝ)) J₀]

/-- **`1[n ≤ Y_c] − h_J = h_Ω`** for `1 ≤ D ≤ 2^{J₀}`, `J₀ ≤ J` and `4·2^{J₀+1}/(kQ) ≤ Y_c`. -/
theorem hYc_sub_hJ {Q : ℝ} (hQ : 0 < Q) {k : ℕ} (hk : k ≠ 0) {J J₀ D : ℕ} {Yc : ℝ} (hD1 : 1 ≤ D)
    (hDJ : (D : ℝ) ≤ 2 ^ J₀) (hJJ : J₀ ≤ J) (hYc : 4 * 2 ^ (J₀ + 1) / (k * Q) ≤ Yc) (n : ℕ) :
    (if ((n : ℕ) : ℝ) ≤ Yc then (1 : ℂ) else 0) - hJ Q k J D n = hOm Q k J₀ D Yc n := by
  have hJ' : hJ Q k J D n = ∑ j ∈ range (J₀ + 2), if ((n : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
      (omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ) else 0 := by
    unfold hJ
    symm
    refine sum_subset (range_subset_range.2 (by omega)) fun j _ hj ↦ ?_
    rw [mem_range, not_lt] at hj
    rw [omega0_dyadic_eq_zero hDJ hj]; simp
  have h1 : (1 : ℂ) = ∑ j ∈ range (J₀ + 2), (omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ) := by
    have hD' : (1 / 2 : ℝ) ≤ D := by
      have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
      linarith
    rw [← Complex.ofReal_sum, sum_omega0_eq_one hD' hDJ]
    simp
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hmono : ∀ j ∈ range (J₀ + 2), 4 * (2 : ℝ) ^ j / (k * Q) ≤ Yc := by
    intro j hj
    rw [mem_range] at hj
    refine le_trans ?_ hYc
    gcongr
    · norm_num
    · omega
  rw [hJ']
  unfold hOm
  split_ifs with hn
  · rw [h1, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    by_cases hc : ((n : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q)
    · rw [if_pos hc, if_neg (fun h ↦ (not_lt.2 hc) h.1), sub_self]
    · rw [if_neg hc, if_pos ⟨not_le.1 hc, hn⟩, sub_zero]
  · rw [zero_sub, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [if_neg (fun h ↦ hn (h.trans (hmono j hj))), if_neg (fun h ↦ hn h.2), neg_zero]

end Young.Hybrid
