/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Lemma54

/-!
# The gcd structure and the key Möbius identity (blueprint, Sections S_∞ and main term)

Two elementary facts behind the blueprint of Young's Sections 5.4–5.5.

* `gcd_mul_cross` (**Lemma A**): if `(a₁, b₁) = (a₂, b₂) = 1` then
  `gcd(a₁b₂, a₂b₁) = (a₁, a₂)(b₁, b₂)`. This is what makes the cross terms
  `m₁ = a₁b₂/(g₁g₂)`, `m₂ = a₂b₁/(g₁g₂)` coprime.
* `sum_moebius_smooth_eq` (**the key identity**): for `g, D ≠ 0` and any `G`,
  `∑_{d ∣ g} μ(d) ∑_{r ∣ D, r ∣ g^∞, dr ∣ D} G(dr) = G(1)`.
  It replaces Young's four-way split (5.39) in the main-term cancellation: the per-pair weight of
  `S⁽⁰⁾_{∞,1}` minus that of `S⁽⁰⁾_{≤Y}` becomes a single error sum.

Here `r ∣ g^∞` is expressed as `r.primeFactors ⊆ g.primeFactors`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Young.Hybrid

/-- **Lemma A.** For coprime pairs `(a₁, b₁)` and `(a₂, b₂)`,
`gcd(a₁b₂, a₂b₁) = gcd(a₁, a₂) · gcd(b₁, b₂)`. -/
theorem gcd_mul_cross {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hb₂ : b₂ ≠ 0) (h₁ : a₁.Coprime b₁) (h₂ : a₂.Coprime b₂) :
    Nat.gcd (a₁ * b₂) (a₂ * b₁) = Nat.gcd a₁ a₂ * Nat.gcd b₁ b₂ := by
  have hx : a₁ * b₂ ≠ 0 := mul_ne_zero ha₁ hb₂
  have hy : a₂ * b₁ ≠ 0 := mul_ne_zero ha₂ hb₁
  have hga : Nat.gcd a₁ a₂ ≠ 0 := Nat.gcd_ne_zero_left ha₁
  have hgb : Nat.gcd b₁ b₂ ≠ 0 := Nat.gcd_ne_zero_left hb₁
  refine Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hx) (mul_ne_zero hga hgb) fun p ↦ ?_
  rw [Nat.factorization_gcd hx hy, Nat.factorization_mul hga hgb, Nat.factorization_gcd ha₁ ha₂,
    Nat.factorization_gcd hb₁ hb₂, Nat.factorization_mul ha₁ hb₂, Nat.factorization_mul ha₂ hb₁]
  simp only [Finsupp.inf_apply, Finsupp.add_apply]
  have c₁ : a₁.factorization p = 0 ∨ b₁.factorization p = 0 := by
    by_contra h
    push Not at h
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.2 h.1)
    have := Nat.Coprime.coprime_dvd_left
      (Nat.dvd_of_factorization_pos h.1) (Nat.Coprime.coprime_dvd_right
        (Nat.dvd_of_factorization_pos h.2) h₁)
    exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)
  have c₂ : a₂.factorization p = 0 ∨ b₂.factorization p = 0 := by
    by_contra h
    push Not at h
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.2 h.1)
    have := Nat.Coprime.coprime_dvd_left
      (Nat.dvd_of_factorization_pos h.1) (Nat.Coprime.coprime_dvd_right
        (Nat.dvd_of_factorization_pos h.2) h₂)
    exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)
  rcases c₁ with h | h <;> rcases c₂ with h' | h' <;> simp only [h, h'] <;> omega

/-- The `g`-smooth divisors of `D`: `r ∣ D` with every prime factor of `r` dividing `g`. -/
noncomputable def smoothDivisors (g D : ℕ) : Finset ℕ :=
  D.divisors.filter fun r ↦ r.primeFactors ⊆ g.primeFactors

theorem mem_smoothDivisors {g D r : ℕ} :
    r ∈ smoothDivisors g D ↔ (r ∣ D ∧ D ≠ 0) ∧ r.primeFactors ⊆ g.primeFactors := by
  simp [smoothDivisors, Nat.mem_divisors]

/-- A `g`-smooth number coprime to `g` is `1`. -/
theorem eq_one_of_smooth_of_coprime {g n : ℕ} (hn : n ≠ 0) (hs : n.primeFactors ⊆ g.primeFactors)
    (hc : Nat.Coprime g n) : n = 1 := by
  have : n.primeFactors = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    exact (Finset.disjoint_left.1 hc.disjoint_primeFactors (hs hp)) hp
  rcases Nat.primeFactors_eq_empty.1 this with h | h
  · exact absurd h hn
  · exact h

/-- **The key identity.** For `g, D ≠ 0` and any `G : ℕ → ℂ`,
`∑_{d ∣ g} μ(d) ∑_{r ∣ D, r ∣ g^∞} [dr ∣ D] G(dr) = G(1)`. -/
theorem sum_moebius_smooth_eq {g D : ℕ} (hg : g ≠ 0) (hD : D ≠ 0) (G : ℕ → ℂ) :
    ∑ d ∈ g.divisors, ∑ r ∈ smoothDivisors g D,
      (if d * r ∣ D then (μ d : ℂ) * G (d * r) else 0) = G 1 := by
  classical
  -- Collect the terms by `n = d r`, a `g`-smooth divisor of `D`.
  set P := (g.divisors ×ˢ smoothDivisors g D).filter fun x ↦ x.1 * x.2 ∣ D with hP
  have h1 : ∑ d ∈ g.divisors, ∑ r ∈ smoothDivisors g D,
      (if d * r ∣ D then (μ d : ℂ) * G (d * r) else 0) =
      ∑ x ∈ P, (μ x.1 : ℂ) * G (x.1 * x.2) := by
    rw [hP, sum_filter, sum_product]
  have hmaps : ∀ x ∈ P, x.1 * x.2 ∈ smoothDivisors g D := by
    intro x hx
    simp only [hP, mem_filter, mem_product] at hx
    obtain ⟨⟨hd, hr⟩, hdiv⟩ := hx
    rw [mem_smoothDivisors] at hr ⊢
    refine ⟨⟨hdiv, hD⟩, ?_⟩
    have hd0 : x.1 ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    have hr0 : x.2 ≠ 0 := fun h ↦ hD (Nat.eq_zero_of_zero_dvd (h ▸ hr.1.1))
    rw [Nat.primeFactors_mul hd0 hr0]
    exact union_subset (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hg) hr.2
  rw [h1, ← sum_fiberwise_of_maps_to hmaps]
  -- Each fibre is `∑_{d ∣ (g, n)} μ(d)`, which is `[n = 1]`.
  have hfib : ∀ n ∈ smoothDivisors g D,
      ∑ x ∈ P with x.1 * x.2 = n, (μ x.1 : ℂ) * G (x.1 * x.2) =
      G n * ∑ d ∈ (Nat.gcd g n).divisors, (μ d : ℂ) := by
    intro n hn
    rw [mem_smoothDivisors] at hn
    have hn0 : n ≠ 0 := fun h ↦ hD (Nat.eq_zero_of_zero_dvd (h ▸ hn.1.1))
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
      simp only [hP, mem_filter, mem_product, Nat.mem_divisors]
      refine ⟨⟨⟨⟨hdg, hg⟩, ?_⟩, by rw [hdr]; exact hn.1.1⟩, hdr⟩
      rw [mem_smoothDivisors]
      refine ⟨⟨(Nat.div_dvd_of_dvd hdn).trans hn.1.1, hD⟩, ?_⟩
      exact (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdn) hn0).trans hn.2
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
  have hfin : ∀ n ∈ smoothDivisors g D, G n * ∑ d ∈ (Nat.gcd g n).divisors, (μ d : ℂ) =
      if n = 1 then G 1 else 0 := by
    intro n hn
    rw [sum_moebius_divisors_eq]
    rw [mem_smoothDivisors] at hn
    have hn0 : n ≠ 0 := fun h ↦ hD (Nat.eq_zero_of_zero_dvd (h ▸ hn.1.1))
    by_cases h : n = 1
    · subst h; simp
    · have : Nat.gcd g n ≠ 1 := fun hc ↦ h (eq_one_of_smooth_of_coprime hn0 hn.2 hc)
      simp [h, this]
  rw [sum_congr rfl hfin, sum_ite_eq']
  have : 1 ∈ smoothDivisors g D := by
    rw [mem_smoothDivisors]
    exact ⟨⟨one_dvd D, hD⟩, by simp⟩
  simp [this]

end Young.Hybrid
