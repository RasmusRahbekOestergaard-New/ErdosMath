import ElliottHalberstam.Reduction
import ElliottHalberstam.Asymptotics
import ElliottHalberstam.Equivalence

/-!
# A cancellation-preserving primitive-character criterion

Keep the Fourier phases until after summing over the nonprincipal characters.
Replacing each character by its primitive inducer costs at most ω(q) log ⌊x⌋
per modulus, small enough for every fixed level less than one.
-/

open Finset ArithmeticFunction
open scoped Classical

namespace ElliottHalberstam

/-- The nonprincipal Fourier sum with each twisted ψ evaluated at its conductor.
The phase is still evaluated modulo q. -/
noncomputable def primitiveWave (x : ℝ) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) : ℂ :=
  ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q),
    (starRingEnd ℂ) (χ a) * psiChar x χ.primitiveCharacter

/-- Maximum over reduced residues, with the norm outside the character sum.
Set the unused q = 0 term to zero. -/
noncomputable def EPrimitive (x : ℝ) (q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ⨆ a : (ZMod q)ˣ, ‖primitiveWave x a‖ / (q.totient : ℝ)

/-- The principal term and each induction error cost at most the same sum T.
There are exactly φ(q) such terms, cancelling the normalisation. -/
theorem primitiveWave_error (x : ℝ) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    |abs (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) -
      ‖primitiveWave x a‖ / (q.totient : ℝ)| ≤
        (q.primeFactors.card : ℝ) * Real.log (⌊x⌋₊ : ℝ) := by
  let T := ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n
  let S := univ.erase (1 : DirichletCharacter ℂ q)
  let D := psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hc : (S.card : ℝ) + 1 = q.totient := by
    have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [Nat.card_eq_fintype_card] at h
    dsimp [S]
    rw [card_erase_of_mem (mem_univ _), card_univ, h]
    have : 1 ≤ q.totient := Nat.totient_pos.2 (NeZero.pos q)
    push_cast [Nat.cast_sub this]
    ring
  have he : (((q.totient : ℝ) * D : ℝ) : ℂ) - primitiveWave x a =
      (psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)) +
      ∑ χ ∈ S, (starRingEnd ℂ) (χ a) * (psiChar x χ - psiChar x χ.primitiveCharacter) := by
    have h := totient_mul_psiMod x a
    rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q))] at h
    have h1 : (1 : DirichletCharacter ℂ q) (a : ZMod q) = 1 := MulChar.one_apply_coe a
    rw [h1, map_one, one_mul] at h
    dsimp [D, primitiveWave, S]
    rw [mul_sub, mul_div_cancel₀ _ hp.ne']
    push_cast
    simp only [mul_sub, sum_sub_distrib]
    rw [h]
    ring
  have hb : ‖(((q.totient : ℝ) * D : ℝ) : ℂ) - primitiveWave x a‖ ≤
      (q.totient : ℝ) * T := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have ht : (q.totient : ℝ) * T = T + ∑ _χ ∈ S, T := by
      rw [sum_const, nsmul_eq_mul, ← hc]; ring
    rw [ht]
    refine add_le_add (norm_psiChar_one_sub_le q x) ((norm_sum_le _ _).trans ?_)
    refine sum_le_sum fun χ _ ↦ ?_
    rw [norm_mul, RCLike.norm_conj, χ.unit_norm_eq_one a, one_mul]
    exact norm_psiChar_sub_primitive_le χ x
  have h := (abs_norm_sub_norm_le _ _).trans hb
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hp] at h
  refine le_trans ?_ (sum_vonMangoldt_not_coprime_le_card (NeZero.ne q) ⌊x⌋₊)
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub, mul_div_cancel₀ _ hp.ne']
  exact h

/-- The two maxima differ by at most the cost of induction, even when
their maximising residues differ. -/
theorem abs_EPsi_sub_EPrimitive_le (x : ℝ) {q : ℕ} [NeZero q] :
    |EPsi x q - EPrimitive x q| ≤
      (q.primeFactors.card : ℝ) * Real.log (⌊x⌋₊ : ℝ) := by
  let F := fun a : (ZMod q)ˣ ↦ |psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)|
  let G := fun a : (ZMod q)ˣ ↦ ‖primitiveWave x a‖ / (q.totient : ℝ)
  have he : EPrimitive x q = ⨆ a, G a := by
    rw [EPrimitive, dif_neg (NeZero.ne q)]
  have hf : EPsi x q = ⨆ a, F a := rfl
  have hb (a : (ZMod q)ˣ) : |F a - G a| ≤
      (q.primeFactors.card : ℝ) * Real.log (⌊x⌋₊ : ℝ) := primitiveWave_error x a
  rw [hf, he, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun a ↦ ?_
    linarith [(abs_sub_le_iff.mp (hb a)).1, le_ciSup (Set.finite_range G).bddAbove a]
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun a ↦ ?_
    linarith [(abs_sub_le_iff.mp (hb a)).2, le_ciSup (Set.finite_range F).bddAbove a]

/-- Linear dependence on Q, up to logarithms, instead of Q² log x. -/
theorem sum_abs_EPsi_sub_EPrimitive_le {x : ℝ} (hx : 2 < x) {Q : ℕ} (hQ : (Q : ℝ) ≤ x) :
    ∑ q ∈ Icc 1 Q, |EPsi x q - EPrimitive x q| ≤ 3 * Real.log x ^ 2 * Q := by
  have hf : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  calc
    _ ≤ ∑ _q ∈ Icc 1 Q, 3 * Real.log x * Real.log x := by
      refine sum_le_sum fun q hq ↦ ?_
      obtain ⟨hpos, hle⟩ := mem_Icc.mp hq
      have : NeZero q := ⟨by omega⟩
      have hp : q.primeFactors.card ≤ Nat.log 2 q := by
        refine Nat.le_log_of_pow_le (by norm_num) ?_
        calc 2 ^ #q.primeFactors ≤ ∏ p ∈ q.primeFactors, p :=
              pow_card_le_prod _ _ _ fun p h ↦ (Nat.prime_of_mem_primeFactors h).two_le
          _ ≤ q := Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd q)
      have hd : (q.primeFactors.card : ℝ) ≤ 3 * Real.log x :=
        le_trans (Nat.cast_le.mpr (hp.trans (Nat.le_succ _)))
          (natLog_add_one_le hx ((Nat.cast_le.mpr hle).trans hQ))
      exact (abs_EPsi_sub_EPrimitive_le x).trans
        (mul_le_mul hd (Real.log_le_log (by positivity) (Nat.floor_le (by linarith)))
          (Real.log_natCast_nonneg _) ((Nat.cast_nonneg _).trans hd))
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc]; simp; ring

/-- The cancellation required at a fixed level. -/
def PrimitiveCancellation (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
    ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPrimitive x q ≤ C * x / Real.log x ^ A

/-- Both directions preserve the level, including at and above 1/2. -/
theorem ehLevelPsi_iff_primitiveCancellation {θ : ℝ} (hθ : θ < 1) :
    EHLevelPsi θ ↔ PrimitiveCancellation θ := by
  have he (A : ℝ) (hA : 0 < A) :
      ∃ K > (0 : ℝ), ∀ x : ℝ, 2 < x →
        |(∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPsi x q) - ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPrimitive x q| ≤
          K * x / Real.log x ^ A := by
    obtain ⟨C, hC, hb⟩ := absorb 2 hθ hA
    refine ⟨3 * C, by positivity, fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := by linarith
    have hf := Nat.floor_le (Real.rpow_nonneg (by linarith : 0 ≤ x) θ)
    have hQ : (⌊x ^ θ⌋₊ : ℝ) ≤ x :=
      hf.trans ((Real.rpow_le_rpow_of_exponent_le hx1 hθ.le).trans_eq (Real.rpow_one x))
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_abs_EPsi_sub_EPrimitive_le hx hQ).trans ?_)
    calc
      _ ≤ 3 * Real.log x ^ 2 * x ^ θ := mul_le_mul_of_nonneg_left hf (by positivity)
      _ = 3 * (Real.log x ^ 2 * x ^ θ) := by ring
      _ ≤ 3 * (C * (x / Real.log x ^ A)) := mul_le_mul_of_nonneg_left (hb x hx) (by norm_num)
      _ = _ := by ring
  constructor
  · intro h A hA
    obtain ⟨C, hC, hc⟩ := h A hA
    obtain ⟨K, hK, hk⟩ := he A hA
    refine ⟨C + K, by positivity, fun x hx ↦ ?_⟩
    rw [add_mul, add_div]
    linarith only [hc x hx, (abs_sub_le_iff.mp (hk x hx)).2]
  · intro h A hA
    obtain ⟨C, hC, hc⟩ := h A hA
    obtain ⟨K, hK, hk⟩ := he A hA
    refine ⟨C + K, by positivity, fun x hx ↦ ?_⟩
    rw [add_mul, add_div]
    linarith only [hc x hx, (abs_sub_le_iff.mp (hk x hx)).1]

/-- The full conjecture is equivalent to the primitive cancellation estimates. -/
theorem elliottHalberstamConjecture_iff_primitiveCancellation :
    ElliottHalberstamConjecture ↔ ∀ θ : ℝ, θ < 1 → PrimitiveCancellation θ := by
  rw [elliottHalberstamConjecture_iff_psi]
  exact ⟨fun h θ hθ ↦ (ehLevelPsi_iff_primitiveCancellation hθ).mp (h θ hθ),
    fun h θ hθ ↦ (ehLevelPsi_iff_primitiveCancellation hθ).mpr (h θ hθ)⟩

end ElliottHalberstam
