module

public import Deligne.KloostermanWeil

/-!
# Complete inverse sums on squarefree moduli (Song–Yue, Lemma 2.22)

Song and Yue's Lemma 2.22 (H₁ ≤ 168 paper) states: for squarefree `q`, `a` coprime to `q` and
integers `r, s`,

  |∑*_{u mod q} e((r u + s a ū)/q)| ≪ τ(q)^{O(1)} √q · (r, s, q)^{1/2}.

We prove it with the explicit constant `2^ω(q) = τ(q)`:

  `‖inverseSum q a r s‖ ≤ 2 ^ ω(q) · √q · √gcd(r, s, q)`.

The proof is the one in the paper: Weil's bound at each prime where `r` or `s` is nonzero, the
trivial value `p - 1` where both vanish, and the Chinese remainder theorem. Weil's bound is the
vendored `KloostermanWeil.prime_bound`, proved without extra axioms.
-/

@[expose] public section

namespace Deligne

open KloostermanWeil

/-- The complete inverse sum `∑*_{u mod q} e((r u + s a ū)/q)` of Song–Yue Lemma 2.22. -/
noncomputable def inverseSum (q : ℕ) [NeZero q] (a : ZMod q) (r s : ℤ) : ℂ :=
  ∑ u : (ZMod q)ˣ,
    ZMod.stdAddChar ((r : ZMod q) * (u : ZMod q) + (s : ZMod q) * a * ((u⁻¹ : (ZMod q)ˣ) : ZMod q))

lemma inverseSum_eq (q : ℕ) [NeZero q] (a : ZMod q) (r s : ℤ) :
    inverseSum q a r s = kloostermanUnitSum q ((s : ZMod q) * a) (r : ZMod q) := rfl

lemma kloostermanUnitSum_zero_zero (q : ℕ) [NeZero q] :
    kloostermanUnitSum q 0 0 = (Fintype.card (ZMod q)ˣ : ℂ) := by
  simp [kloostermanUnitSum]

/-- The prime case, in the integer form used for the induction. -/
lemma norm_kloostermanUnitSum_prime_le (p : ℕ) [hp : Fact p.Prime] (a : ZMod p) (ha : IsUnit a)
    (r s : ℤ) :
    ‖kloostermanUnitSum p ((s : ZMod p) * a) (r : ZMod p)‖ ≤
      2 * Real.sqrt p * Real.sqrt (Nat.gcd (Int.gcd r s) p) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  by_cases hdvd : p ∣ Int.gcd r s
  · have hd : (p : ℤ) ∣ (Int.gcd r s : ℤ) := by exact_mod_cast hdvd
    obtain ⟨hr, hs⟩ := Int.dvd_coe_gcd_iff.mp hd
    have hr0 : (r : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mpr hr
    have hs0 : (s : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd s p).mpr hs
    have hg : Nat.gcd (Int.gcd r s) p = p := Nat.gcd_eq_right hdvd
    rw [hr0, hs0, zero_mul, kloostermanUnitSum_zero_zero, hg, ZMod.card_units_eq_totient,
      Nat.totient_prime hp.out]
    have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (by positivity)
    rw [Complex.norm_natCast, Nat.cast_sub hp.out.one_le, mul_assoc, hsq]
    push_cast
    linarith
  · have hg : Nat.gcd (Int.gcd r s) p = 1 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hdvd)
    rw [hg, Nat.cast_one, Real.sqrt_one, mul_one]
    apply kloostermanUnitSum_prime_le_two_sqrt_of_not_both_zero prime_bound
    by_contra hcon
    push Not at hcon
    obtain ⟨hsa, hr0⟩ := hcon
    have hs0 : (s : ZMod p) = 0 := by
      rcases mul_eq_zero.mp hsa with h | h
      · exact h
      · exact absurd h ha.ne_zero
    apply hdvd
    have : (p : ℤ) ∣ (Int.gcd r s : ℤ) :=
      Int.dvd_coe_gcd_iff.mpr ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd r p).mp hr0,
        (ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp hs0⟩
    exact_mod_cast this

/-- Multiplying `r` and `s` by an integer coprime to `n` does not change `gcd(r, s, n)`. -/
lemma gcd_mul_mul_gcd {c r s : ℤ} {n : ℕ} (hc : Nat.Coprime c.natAbs n) :
    Nat.gcd (Int.gcd (c * r) (c * s)) n = Nat.gcd (Int.gcd r s) n := by
  rw [Int.gcd_mul_left]
  exact Nat.Coprime.gcd_mul_left_cancel _ hc

lemma natAbs_coprime_of_isCoprime {c : ℤ} {n : ℕ} (h : IsCoprime c (n : ℤ)) :
    Nat.Coprime c.natAbs n := by
  have := Int.isCoprime_iff_gcd_eq_one.mp h
  simpa [Int.gcd] using this

lemma crtLeftCoeff_coprime {m n : ℕ} (hcop : m.Coprime n) :
    Nat.Coprime (crtLeftCoeff m n).natAbs m := by
  apply natAbs_coprime_of_isCoprime
  exact ⟨n, crtRightCoeff m n, by have := crt_bezout hcop; linarith⟩

lemma crtRightCoeff_coprime {m n : ℕ} (hcop : m.Coprime n) :
    Nat.Coprime (crtRightCoeff m n).natAbs n := by
  apply natAbs_coprime_of_isCoprime
  exact ⟨m, crtLeftCoeff m n, by have := crt_bezout hcop; linarith⟩

theorem norm_kloostermanUnitSum_prod_primes_le :
    ∀ (t : Finset ℕ) (Q : ℕ), Q = ∏ p ∈ t, p → ∀ (hQ0 : Q ≠ 0),
      (∀ p ∈ t, p.Prime) → ∀ (a : ZMod Q), IsUnit a → ∀ r s : ℤ,
        ‖@kloostermanUnitSum Q ⟨hQ0⟩ ((s : ZMod Q) * a) (r : ZMod Q)‖ ≤
          (2 : ℝ) ^ t.card * Real.sqrt Q * Real.sqrt (Nat.gcd (Int.gcd r s) Q) := by
  classical
  intro t
  induction t using Finset.induction_on with
  | empty =>
      intro Q hQ hQ0 _ a _ r s
      subst Q
      simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Nat.cast_one, Real.sqrt_one,
        one_mul, Nat.gcd_one_right] at a ⊢
      simp [kloostermanUnitSum]
  | @insert p t hpnot ih =>
      intro Q hQ hQ0 htprime a ha r s
      have hpP : p.Prime := htprime p (by simp)
      have htP : ∀ q ∈ t, q.Prime := fun q hq => htprime q (by simp [hq])
      set M : ℕ := ∏ q ∈ t, q with hMdef
      have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (htP q hq).ne_zero
      have hQeq : Q = p * M := by rw [hQ, Finset.prod_insert hpnot]
      clear hQ
      subst Q
      have : NeZero M := ⟨hM0⟩
      have : Fact p.Prime := ⟨hpP⟩
      have : NeZero (p * M) := ⟨mul_ne_zero hpP.ne_zero hM0⟩
      have hcop : p.Coprime M := by
        apply hpP.coprime_iff_not_dvd.mpr
        intro hpd
        obtain ⟨q, hq, hpq⟩ := (hpP.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hpd
        have : q = p := ((htP q hq).dvd_iff_eq hpP.ne_one).mp hpq
        exact hpnot (this ▸ hq)
      set e := ZMod.chineseRemainder hcop
      set cP : ℤ := crtLeftCoeff p M
      set cM : ℤ := crtRightCoeff p M
      have hpair : IsUnit (e a) := ha.map e.toMonoidHom
      have ha1 : IsUnit (e a).1 := (Prod.isUnit_iff.mp hpair).1
      have ha2 : IsUnit (e a).2 := (Prod.isUnit_iff.mp hpair).2
      have he_int : ∀ z : ℤ, e (z : ZMod (p * M)) = ((z : ZMod p), (z : ZMod M)) := by
        intro z
        rw [map_intCast]
        exact Prod.ext (by simp) (by simp)
      have hleft : ((cP : ZMod p) * (e ((s : ZMod (p * M)) * a)).1) =
          (((cP * s : ℤ)) : ZMod p) * (e a).1 := by
        simp only [map_mul, he_int, Prod.fst_mul]; push_cast; ring
      have hleftb : ((cP : ZMod p) * (e (r : ZMod (p * M))).1) = (((cP * r : ℤ)) : ZMod p) := by
        rw [he_int]; push_cast; ring
      have hright : ((cM : ZMod M) * (e ((s : ZMod (p * M)) * a)).2) =
          (((cM * s : ℤ)) : ZMod M) * (e a).2 := by
        simp only [map_mul, he_int, Prod.snd_mul]; push_cast; ring
      have hrightb : ((cM : ZMod M) * (e (r : ZMod (p * M))).2) = (((cM * r : ℤ)) : ZMod M) := by
        rw [he_int]; push_cast; ring
      have hP := norm_kloostermanUnitSum_prime_le p (e a).1 ha1 (cP * r) (cP * s)
      have hMb := ih M rfl hM0 htP (e a).2 ha2 (cM * r) (cM * s)
      rw [gcd_mul_mul_gcd (crtLeftCoeff_coprime hcop)] at hP
      rw [gcd_mul_mul_gcd (crtRightCoeff_coprime hcop)] at hMb
      rw [norm_kloostermanUnitSum_crt hcop]
      change ‖kloostermanUnitSum p ((cP : ZMod p) * (e ((s : ZMod (p * M)) * a)).1)
          ((cP : ZMod p) * (e (r : ZMod (p * M))).1)‖ *
        ‖kloostermanUnitSum M ((cM : ZMod M) * (e ((s : ZMod (p * M)) * a)).2)
          ((cM : ZMod M) * (e (r : ZMod (p * M))).2)‖ ≤ _
      rw [hleft, hleftb, hright, hrightb]
      have hgcd : Nat.gcd (Int.gcd r s) (p * M) =
          Nat.gcd (Int.gcd r s) p * Nat.gcd (Int.gcd r s) M :=
        Nat.Coprime.gcd_mul _ hcop
      calc _ ≤ (2 * Real.sqrt p * Real.sqrt (Nat.gcd (Int.gcd r s) p)) *
            ((2 : ℝ) ^ t.card * Real.sqrt M * Real.sqrt (Nat.gcd (Int.gcd r s) M)) :=
            mul_le_mul hP hMb (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (insert p t).card * Real.sqrt ((p : ℝ) * M) *
            Real.sqrt ((Nat.gcd (Int.gcd r s) p : ℝ) * Nat.gcd (Int.gcd r s) M) := by
            rw [Finset.card_insert_of_notMem hpnot, pow_succ,
              Real.sqrt_mul (by positivity : (0 : ℝ) ≤ p),
              Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (Nat.gcd (Int.gcd r s) p : ℝ))]
            ring
        _ = _ := by rw [hgcd]; push_cast; ring_nf

/-- **Song–Yue, Lemma 2.22**, with the explicit constant `2 ^ ω(q)`: for squarefree `q`, a unit
`a` modulo `q` and integers `r, s`,
`|∑*_{u mod q} e((r u + s a ū)/q)| ≤ 2 ^ ω(q) · √q · √gcd(r, s, q)`. -/
theorem norm_inverseSum_le {q : ℕ} [NeZero q] (hsq : Squarefree q) (a : ZMod q) (ha : IsUnit a)
    (r s : ℤ) :
    ‖inverseSum q a r s‖ ≤
      (2 : ℝ) ^ q.primeFactors.card * Real.sqrt q * Real.sqrt (Nat.gcd (Int.gcd r s) q) := by
  rw [inverseSum_eq]
  exact norm_kloostermanUnitSum_prod_primes_le q.primeFactors q
    (Nat.prod_primeFactors_of_squarefree hsq).symm (NeZero.ne q)
    (fun p hp => Nat.prime_of_mem_primeFactors hp) a ha r s

end Deligne
