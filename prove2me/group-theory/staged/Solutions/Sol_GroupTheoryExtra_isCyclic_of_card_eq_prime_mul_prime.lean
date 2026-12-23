import Mathlib

/-!
# Cyclic numbers (Szele, 1947)

A positive integer `n` is a *cyclic number* if every group of order `n` is cyclic.
Szele's theorem: this happens exactly when `gcd(n, φ(n)) = 1`.
-/

open Nat

namespace GroupTheoryExtra

/-- If `n` is coprime to `φ n`, then `n` is squarefree. -/
private theorem squarefree_of_coprime_totient {n : ℕ} (h : n.Coprime (φ n)) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp' : p.Prime := hp
  have h1 : φ (p ^ 2) ∣ φ n := Nat.totient_dvd_of_dvd (by rwa [sq])
  rw [Nat.totient_prime_pow hp' (by norm_num), pow_one] at h1
  have h2 : p ∣ φ n := (dvd_mul_right p _).trans h1
  have h3 : p ∣ n := (dvd_mul_right p p).trans hpp
  exact hp'.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h h3 h2)

/-- **Szele's theorem, sufficiency.** A finite group whose order `n` is coprime to `φ n`
is cyclic. -/
private theorem isCyclic_of_coprime_totient {G : Type*} [Group G] [Finite G]
    (h : (Nat.card G).Coprime (φ (Nat.card G))) : IsCyclic G := by
  have hZ : IsZGroup G := IsZGroup.of_squarefree (squarefree_of_coprime_totient h)
  obtain ⟨N, H, ψ, e, hH, hN, -⟩ := isZGroup_iff_exists_mulEquiv.mp hZ
  have hψ : ∀ x, ψ x = 1 := by
    intro x
    rw [← orderOf_eq_one_iff]
    apply Nat.eq_one_of_dvd_coprimes h
    · exact (orderOf_map_dvd ψ x).trans
        ((orderOf_dvd_natCard x).trans (Subgroup.card_subgroup_dvd_card H))
    · refine (orderOf_dvd_natCard _).trans ?_
      rw [IsCyclic.card_mulAut]
      exact Nat.totient_dvd_of_dvd (Subgroup.card_subgroup_dvd_card N)
  have hcomm : ∀ a b : G, a * b = b * a := by
    intro a b
    apply e.injective
    rw [map_mul, map_mul]
    ext
    · simp only [SemidirectProduct.mul_left, hψ, MulAut.one_apply]
      exact congrArg Subtype.val (hN.commGroup.mul_comm _ _)
    · simp only [SemidirectProduct.mul_right]
      exact congrArg Subtype.val (hH.commGroup.mul_comm _ _)
  let _ : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  exact IsCyclic.of_exponent_eq_card (IsZGroup.exponent_eq_card G)

private theorem card_multiplicative_zmod (k : ℕ) [NeZero k] : Nat.card (Multiplicative (ZMod k)) = k := by
  simp [Nat.card_eq_fintype_card]

/-- If `p ^ 2 ∣ n`, there is a non-cyclic group of order `n`, namely
`C_p × C_p × C_{n / p²}`. -/
private theorem exists_not_isCyclic_of_sq_dvd {n p : ℕ} (hp : p.Prime) (hn : 0 < n) (h : p ^ 2 ∣ n) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), Nat.card G = n ∧ ¬ IsCyclic G := by
  obtain ⟨m, rfl⟩ := h
  have hm : 0 < m := Nat.pos_of_mul_pos_left hn
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨Multiplicative (ZMod p) × Multiplicative (ZMod p) × Multiplicative (ZMod m),
    inferInstance, inferInstance, ?_, ?_⟩
  · rw [Nat.card_prod, Nat.card_prod, card_multiplicative_zmod, card_multiplicative_zmod]
    ring
  · intro hc
    have hdvd : Monoid.exponent
        (Multiplicative (ZMod p) × Multiplicative (ZMod p) × Multiplicative (ZMod m)) ∣ p * m := by
      apply Monoid.exponent_dvd_of_forall_pow_eq_one
      have hP : ∀ a : Multiplicative (ZMod p), a ^ p = 1 := fun a => by
        simpa [Nat.card_eq_fintype_card] using (pow_card_eq_one' (x := a))
      have hM : ∀ a : Multiplicative (ZMod m), a ^ m = 1 := fun a => by
        simpa [Nat.card_eq_fintype_card] using (pow_card_eq_one' (x := a))
      rintro ⟨a, b, c⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [pow_mul, hP]
      · simp [pow_mul, hP]
      · simp [mul_comm p m, pow_mul, hM]
    rw [hc.exponent_eq_card] at hdvd
    rw [Nat.card_prod, Nat.card_prod, card_multiplicative_zmod, card_multiplicative_zmod] at hdvd
    have h1 : p * p * m ≤ p * m := Nat.le_of_dvd (Nat.mul_pos hp.pos hm) (by
      rwa [← mul_assoc] at hdvd)
    have h2 : p * m < p * p * m := by
      have := hp.one_lt
      nlinarith [Nat.mul_pos hp.pos hm]
    omega

/-- If `p ∣ n`, `q ∣ n` and `p ∣ q - 1` for primes `p`, `q`, there is a non-abelian (so
non-cyclic) group of order `n`, namely `(C_q ⋊ C_p) × C_{n / pq}`. -/
private theorem exists_not_isCyclic_of_dvd_sub_one {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : 0 < n)
    (hpn : p ∣ n) (hqn : q ∣ n) (hpq : p ∣ q - 1) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), Nat.card G = n ∧ ¬ IsCyclic G := by
  have hne : p ≠ q := by
    rintro rfl
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hpq
    have := hp.one_lt
    omega
  obtain ⟨m, rfl⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).2 hne) hpn hqn
  have hm : 0 < m := Nat.pos_of_mul_pos_left hn
  have : NeZero m := ⟨hm.ne'⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have hcardN : Nat.card (Multiplicative (ZMod q)) = q := by
    simp [Nat.card_eq_fintype_card]
  have hcardA : Nat.card (MulAut (Multiplicative (ZMod q))) = q - 1 := by
    rw [IsCyclic.card_mulAut, hcardN, Nat.totient_prime hq]
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' p (hcardA ▸ hpq)
  have : Finite (Multiplicative (ZMod q) ⋊[(Subgroup.zpowers σ).subtype] Subgroup.zpowers σ) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  refine ⟨(Multiplicative (ZMod q) ⋊[(Subgroup.zpowers σ).subtype] Subgroup.zpowers σ) ×
    Multiplicative (ZMod m), inferInstance, inferInstance, ?_, ?_⟩
  · rw [Nat.card_prod, SemidirectProduct.card, hcardN, Nat.card_zpowers, hσ,
      card_multiplicative_zmod]
    ring
  · intro hc
    have hσ1 : σ ≠ 1 := by
      rintro rfl
      rw [orderOf_one] at hσ
      exact hp.one_lt.ne hσ
    obtain ⟨x, hx⟩ : ∃ x : Multiplicative (ZMod q), σ x ≠ x := by
      by_contra h
      push Not at h
      exact hσ1 (MulEquiv.ext h)
    have key := congrArg (fun g => g.1.left) (hc.commGroup.mul_comm
      (SemidirectProduct.inl x, 1) (SemidirectProduct.inr ⟨σ, Subgroup.mem_zpowers σ⟩, 1))
    simp at key
    exact hx key.symm

/-- **Szele's theorem, necessity.** If `n > 0` is not coprime to `φ n`, there is a non-cyclic
group of order `n`. -/
private theorem exists_not_isCyclic_of_not_coprime_totient {n : ℕ} (hn : 0 < n) (h : ¬ n.Coprime (φ n)) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), Nat.card G = n ∧ ¬ IsCyclic G := by
  obtain ⟨p, hp, hpn, hpφ⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  rw [Nat.totient_eq_prod_factorization hn.ne'] at hpφ
  obtain ⟨q, hq, hdvd⟩ := hp.prime.dvd_finsuppProd_iff.mp hpφ
  rw [Nat.support_factorization] at hq
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  rcases hp.prime.dvd_or_dvd hdvd with h1 | h1
  · have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp (hp.dvd_of_dvd_pow h1)
    subst hpq
    have hk : n.factorization p - 1 ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at h1
      exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
    have hsq : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)
    exact exists_not_isCyclic_of_sq_dvd hp hn hsq
  · exact exists_not_isCyclic_of_dvd_sub_one hp hqprime hn hpn hqn h1

/-- **Szele's theorem (1947).** For `n > 0`, every group of order `n` is cyclic if and only if
`gcd(n, φ(n)) = 1`. -/
private theorem forall_isCyclic_iff_coprime_totient {n : ℕ} (hn : 0 < n) :
    (∀ (G : Type) [Group G] [Finite G], Nat.card G = n → IsCyclic G) ↔ n.Coprime (φ n) := by
  refine ⟨fun hG => ?_, fun h G _ _ hG => isCyclic_of_coprime_totient (hG ▸ h)⟩
  by_contra h
  obtain ⟨G, _, _, hcard, hnc⟩ := exists_not_isCyclic_of_not_coprime_totient hn h
  exact hnc (hG G hcard)

/-- **Groups of order `pq`.** If `p < q` are primes with `p ∤ q - 1`, every group of order `pq`
is cyclic. -/
private theorem isCyclic_of_card_eq_prime_mul_prime {G : Type*} [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (h : ¬ p ∣ q - 1) (hG : Nat.card G = p * q) :
    IsCyclic G := by
  apply isCyclic_of_coprime_totient
  rw [hG, Nat.totient_mul ((Nat.coprime_primes hp hq).2 hpq.ne), Nat.totient_prime hp,
    Nat.totient_prime hq]
  have hp1 := hp.one_lt
  refine Nat.Coprime.mul_left (Nat.Coprime.mul_right ?_ ?_) (Nat.Coprime.mul_right ?_ ?_)
  · exact (hp.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  · exact (hp.coprime_iff_not_dvd).2 h
  · exact (hq.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  · exact (hq.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

/-- Conversely, if `p ∣ q - 1` there is a non-cyclic (indeed non-abelian) group of order `pq`. -/
private theorem exists_not_isCyclic_card_eq_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p ∣ q - 1) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), Nat.card G = p * q ∧ ¬ IsCyclic G :=
  exists_not_isCyclic_of_dvd_sub_one hp hq (Nat.mul_pos hp.pos hq.pos) (dvd_mul_right p q)
    (dvd_mul_left q p) h

end GroupTheoryExtra

theorem solution {G : Type*} [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (h : ¬ p ∣ q - 1) (hG : Nat.card G = p * q) :
    IsCyclic G :=
  GroupTheoryExtra.isCyclic_of_card_eq_prime_mul_prime hp hq hpq h hG
