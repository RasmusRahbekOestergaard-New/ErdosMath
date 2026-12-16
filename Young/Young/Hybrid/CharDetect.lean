/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SInfty
import Young.Hybrid.Reduction

/-!
# Character detection and primitive reduction (blueprint, Prop. 5.5, Step 6)

After the divisor switch the modulus is `r = r₀ r₁` with `r₀ ∣ (k g)^∞` and `(r₁, k g) = 1`, and the
condition `r₁ ∣ m₁ − m₂` is detected by characters mod `r₁`. Each such character is induced by a
unique primitive character `χ*` mod a divisor `q' ∣ r₁`. This file proves the exact identities.

* `sum_char_eq_sum_primitive`: `∑_{θ mod k} G(θ) = ∑_{j ∣ k} ∑*_{ψ mod j} G(ψ lifted to k)`. The lift
  is a bijection from primitive characters at divisors of `k` onto all characters mod `k`.
* `sum_primitive_mul_conj`: character detection through primitive characters,
  `∑_{j ∣ r} ∑*_{ψ mod j} 1[(m₁m₂, r) = 1] ψ(m₁) \bar ψ(m₂) = φ(r) 1[(m₂, r) = 1, m₁ ≡ m₂ (r)]`.
* `kPart_mul_kCompl'` and friends: `r = r_k · r'` with `r_k ∣ k^∞` and `(r', k) = 1`, here used
  with `k g` in place of `k`, and with `q'` for the split `r₁ = q' s₁ s₂`.
* `liftChar_apply_eq`: `χ(m) = χ*(m) 1[(m, s₂) = 1]`, where `s₂` is the part of `r₁/q'` coprime
  to `q'`.
* `totient_split`: `φ(q' s₁ s₂) = φ(q') s₁ φ(s₂)`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid

/-! ### Primitive characters at divisors parametrize all characters -/

theorem conductor_liftChar {k j : ℕ} [NeZero k] (hj : j ∣ k) {ψ : DirichletCharacter ℂ j}
    (hψ : ψ.IsPrimitive) : (liftChar k ⟨j, ψ⟩).conductor = j := by
  simp only [liftChar, dif_pos hj]
  rw [DirichletCharacter.conductor_changeLevel]
  exact hψ

open scoped Classical in
/-- The set of primitive characters at the divisors of `k`. -/
noncomputable def primSigma (k : ℕ) : Finset (Σ j : ℕ, DirichletCharacter ℂ j) :=
  k.divisors.sigma fun j ↦ (univ : Finset (DirichletCharacter ℂ j)).filter (·.IsPrimitive)

theorem mem_primSigma {k : ℕ} {x : Σ j : ℕ, DirichletCharacter ℂ j} :
    x ∈ primSigma k ↔ (x.1 ∣ k ∧ k ≠ 0) ∧ x.2.IsPrimitive := by
  classical
  unfold primSigma
  rw [mem_sigma, Nat.mem_divisors, mem_filter]
  simp

theorem liftChar_injOn {k : ℕ} [NeZero k] : Set.InjOn (liftChar k) (primSigma k) := by
  rintro ⟨j₁, ψ₁⟩ h₁ ⟨j₂, ψ₂⟩ h₂ h
  rw [mem_coe, mem_primSigma] at h₁ h₂
  have hj : j₁ = j₂ := by
    have hc := congrArg DirichletCharacter.conductor h
    rwa [conductor_liftChar h₁.1.1 h₁.2, conductor_liftChar h₂.1.1 h₂.2] at hc
  subst hj
  simp only [liftChar, dif_pos h₁.1.1] at h
  rw [DirichletCharacter.changeLevel_injective h₁.1.1 h]

/-- **Every character mod `k` is the lift of exactly one primitive character at a divisor of `k`.** -/
theorem sum_char_eq_sum_primitive {k : ℕ} [NeZero k] {β : Type*} [AddCommMonoid β]
    (G : DirichletCharacter ℂ k → β) :
    ∑ θ, G θ = ∑ x ∈ primSigma k, G (liftChar k x) := by
  refine (sum_nbij (liftChar k) (fun _ _ ↦ mem_univ _) liftChar_injOn ?_ fun _ _ ↦ rfl).symm
  intro θ _
  refine ⟨⟨θ.conductor, θ.primitiveCharacter⟩, ?_, ?_⟩
  · rw [mem_coe, mem_primSigma]
    exact ⟨⟨θ.conductor_dvd_level, NeZero.ne k⟩, θ.primitiveCharacter_isPrimitive⟩
  · simp only [liftChar, dif_pos θ.conductor_dvd_level]
    exact θ.changeLevel_primitiveCharacter

theorem liftChar_apply {k : ℕ} {x : Σ j : ℕ, DirichletCharacter ℂ j} (hx : x.1 ∣ k) (n : ℕ) :
    liftChar k x n = if Nat.Coprime n k then x.2 n else 0 := by
  simp only [liftChar, dif_pos hx]
  exact changeLevel_apply_nat hx x.2 n

open scoped Classical in
/-- **Character detection through primitive characters**: for `r ≠ 0`,
`∑_{j ∣ r} ∑*_{ψ mod j} 1[(m₁m₂, r) = 1] ψ(m₁) \bar ψ(m₂) = φ(r) 1[(m₂, r) = 1, m₁ ≡ m₂ (mod r)]`. -/
theorem sum_primitive_mul_conj {r : ℕ} [NeZero r] (m₁ m₂ : ℕ) :
    ∑ x ∈ primSigma r, (if Nat.Coprime (m₁ * m₂) r then x.2 m₁ * conj (x.2 m₂) else 0) =
      if Nat.Coprime m₂ r ∧ (m₁ : ZMod r) = m₂ then (r.totient : ℂ) else 0 := by
  rw [← sum_char_mul_conj m₁ m₂, sum_char_eq_sum_primitive]
  refine sum_congr rfl fun x hx ↦ ?_
  have hx1 : x.1 ∣ r := ((mem_primSigma.1 hx).1).1
  rw [liftChar_apply hx1, liftChar_apply hx1]
  by_cases h1 : Nat.Coprime m₁ r
  · by_cases h2 : Nat.Coprime m₂ r
    · rw [if_pos (Nat.Coprime.mul_left h1 h2), if_pos h1, if_pos h2]
    · rw [if_neg fun h ↦ h2 (Nat.coprime_mul_iff_left.1 h).2, if_neg h2]
      simp
  · rw [if_neg fun h ↦ h1 (Nat.coprime_mul_iff_left.1 h).1, if_neg h1]
    simp

/-! ### Smooth and coprime parts -/

theorem prime_dvd_of_dvd_kPart {q k p : ℕ} (hp : p.Prime) (h : p ∣ kPart q k) : p ∣ k := by
  unfold kPart at h
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
  rw [mem_filter] at ha
  have := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors ha.1)).1
    (hp.dvd_of_dvd_pow hpa)
  rw [this]; exact ha.2

theorem kPart_coprime_kCompl (q k : ℕ) : Nat.Coprime (kPart q k) (kCompl q k) := by
  refine Nat.coprime_of_dvd fun p hp h1 h2 ↦ ?_
  have hk : p ∣ k := prime_dvd_of_dvd_kPart hp h1
  have := Nat.Coprime.coprime_dvd_left h2 (kCompl_coprime q k)
  exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hk)

theorem primeFactors_kPart_subset {q k : ℕ} (hk : k ≠ 0) :
    (kPart q k).primeFactors ⊆ k.primeFactors := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp ⊢
  exact ⟨hp.1, prime_dvd_of_dvd_kPart hp.1 hp.2.1, hk⟩

/-- `φ(a b) = φ(a) b` when every prime factor of `b` divides `a`. -/
theorem totient_mul_of_primeFactors_subset {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : b.primeFactors ⊆ a.primeFactors) : (a * b).totient = a.totient * b := by
  have hpf : (a * b).primeFactors = a.primeFactors := by
    rw [Nat.primeFactors_mul ha hb, union_eq_left.2 h]
  have h1 := Nat.totient_mul_prod_primeFactors (a * b)
  have h2 := Nat.totient_mul_prod_primeFactors a
  rw [hpf] at h1
  have hP : 0 < ∏ p ∈ a.primeFactors, p :=
    prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  refine Nat.eq_of_mul_eq_mul_right hP ?_
  rw [h1, mul_comm a b, mul_assoc, ← h2]
  ring

/-- **`φ(q' s₁ s₂) = φ(q') s₁ φ(s₂)`**, where for `t ≠ 0`, `s₁` is the `q'`-smooth part of `t` and
`s₂` its part coprime to `q'`. -/
theorem totient_split {q' t : ℕ} (hq : q' ≠ 0) (ht : t ≠ 0) :
    (q' * t).totient = q'.totient * kPart t q' * (kCompl t q').totient := by
  have hs1 : kPart t q' ≠ 0 := (kPart_pos t q').ne'
  have hs2 : kCompl t q' ≠ 0 := fun h ↦ ht (by rw [← kPart_mul_kCompl ht q', h, mul_zero])
  conv_lhs => rw [← kPart_mul_kCompl ht q', ← mul_assoc]
  have hcop : Nat.Coprime (q' * kPart t q') (kCompl t q') :=
    Nat.Coprime.mul_left (kCompl_coprime t q').symm (kPart_coprime_kCompl t q')
  rw [Nat.totient_mul hcop, totient_mul_of_primeFactors_subset hq hs1
    (primeFactors_kPart_subset hq)]

/-- `(m, q' t) = 1` iff `(m, q') = 1` and `(m, s₂) = 1`: the primes of `s₁` divide `q'`. -/
theorem coprime_mul_iff_kCompl {m q' t : ℕ} (_hq : q' ≠ 0) (ht : t ≠ 0) :
    Nat.Coprime m (q' * t) ↔ Nat.Coprime m q' ∧ Nat.Coprime m (kCompl t q') := by
  conv_lhs => rw [← kPart_mul_kCompl ht q', ← mul_assoc]
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    refine Nat.coprime_of_dvd fun p hp hm hs ↦ ?_
    have := prime_dvd_of_dvd_kPart hp hs
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hm h1) this)

/-- **`χ(m) = χ*(m) 1[(m, s₂) = 1]`**: the lift to level `q' t` of a character `ψ` mod `q'`
agrees with `ψ` except at the `m` sharing a prime with `s₂`, the part of `t` coprime to `q'`. -/
theorem liftChar_apply_eq {q' t : ℕ} (hq : q' ≠ 0) (ht : t ≠ 0) (ψ : DirichletCharacter ℂ q')
    (m : ℕ) :
    liftChar (q' * t) ⟨q', ψ⟩ m = ψ m * (if Nat.Coprime m (kCompl t q') then 1 else 0) := by
  rw [liftChar_apply (k := q' * t) (x := ⟨q', ψ⟩) (Dvd.intro t rfl)]
  simp only [coprime_mul_iff_kCompl hq ht]
  by_cases h1 : Nat.Coprime m q'
  · by_cases h2 : Nat.Coprime m (kCompl t q')
    · rw [if_pos ⟨h1, h2⟩, if_pos h2, mul_one]
    · rw [if_neg fun h ↦ h2 h.2, if_neg h2, mul_zero]
  · have : ψ m = 0 := char_natCast_eq_zero ψ (fun h ↦ h1 h)
    rw [if_neg fun h ↦ h1 h.1, this, zero_mul]

end Young.Hybrid
