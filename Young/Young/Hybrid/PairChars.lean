/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.PairDecomp
import Young.Hybrid.CondProd

/-!
# The characters of a decomposed pair (Theorem 1.5, stage C: (4.17), (4.24))

After Lemma 4.11 a pair of characters is `χᵢ = χᵢ' ζᵢ (γ ψᵢ)` (moduli `aᵢ`, `Pᵢ`, `R`) and
`θᵢ = δ θᵢ'`. The averaging characters `γ`, `δ` cancel in `\bar{χ₁θ₁} χ₂θ₂`:

* `conj_mul_decomp`: `\bar{χ₁θ₁}(n) χ₂θ₂(n) = \bar{Φ₁(n)} Φ₂(n) 1[(n, Rk) = 1]`, with the side
  values `Φᵢ(n) = χᵢ'(n) ζᵢ(n) ψᵢ(n) θᵢ'(n)` (`sideVal`), each depending on one side only.
* `isPrimitive_of_prodChar_left/right`: the CRT components of a primitive character are
  primitive.
-/

open Finset DirichletCharacter
open scoped ComplexConjugate

namespace Young.Hybrid

theorem changeLevel_apply_coprime {n m : ℕ} (hm : n ∣ m) (ψ : DirichletCharacter ℂ n) {a : ℕ}
    (ha : Nat.Coprime a m) : changeLevel hm ψ a = ψ a := by
  have hc : IsCoprime (a : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.2 ha
  have := changeLevel_eq_cast_of_dvd' ψ hm hc
  simpa using this

theorem conj_mul_self_char {R : ℕ} (γ : DirichletCharacter ℂ R) (n : ℕ) :
    conj (γ n) * γ n = if Nat.Coprime n R then 1 else 0 := by
  split_ifs with h
  · have hu : IsUnit (n : ZMod R) := (ZMod.isUnit_iff_coprime n R).2 h
    rw [show conj (γ n) = star (γ n) from rfl, MulChar.star_apply', ← MulChar.mul_apply,
      inv_mul_cancel, MulChar.one_apply hu]
  · rw [char_natCast_eq_zero γ h, mul_zero]

/-- The side value `Φ(n) = χ'(n) ζ(n) ψ(n) θ'(n)`. -/
noncomputable def sideVal {a P r' k' : ℕ} (χ' : DirichletCharacter ℂ a)
    (ζ : DirichletCharacter ℂ P) (ψ : DirichletCharacter ℂ r') (θ' : DirichletCharacter ℂ k')
    (n : ℕ) : ℂ :=
  χ' n * ζ n * ψ n * θ' n

/-- **The averaging characters cancel**: `\bar{χ₁θ₁}(n) χ₂θ₂(n) = \bar{Φ₁(n)} Φ₂(n) 1[(n, Rk) = 1]`. -/
theorem conj_mul_decomp {a b P₁ P₂ R r' k k' : ℕ} (hr : r' ∣ R) (hk : k' ∣ k)
    (γ : DirichletCharacter ℂ R) (δ : DirichletCharacter ℂ k)
    (χ₁' : DirichletCharacter ℂ a) (ζ₁ : DirichletCharacter ℂ P₁) (ψ₁ : DirichletCharacter ℂ r')
    (θ₁' : DirichletCharacter ℂ k')
    (χ₂' : DirichletCharacter ℂ b) (ζ₂ : DirichletCharacter ℂ P₂) (ψ₂ : DirichletCharacter ℂ r')
    (θ₂' : DirichletCharacter ℂ k') (n : ℕ) :
    conj (prodChar χ₁' (prodChar ζ₁ (γ * changeLevel hr ψ₁)) n * (δ * changeLevel hk θ₁') n) *
        (prodChar χ₂' (prodChar ζ₂ (γ * changeLevel hr ψ₂)) n * (δ * changeLevel hk θ₂') n) =
      conj (sideVal χ₁' ζ₁ ψ₁ θ₁' n) * sideVal χ₂' ζ₂ ψ₂ θ₂' n *
        if Nat.Coprime n (R * k) then 1 else 0 := by
  simp only [prodChar_apply, MulChar.mul_apply]
  have e : ∀ (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ g d : ℂ),
      conj (A₁ * (B₁ * (g * C₁)) * (d * D₁)) * (A₂ * (B₂ * (g * C₂)) * (d * D₂)) =
        conj (A₁ * B₁ * C₁ * D₁) * (A₂ * B₂ * C₂ * D₂) * (conj g * g) * (conj d * d) := by
    intros; simp only [map_mul]; ring
  rw [e, conj_mul_self_char, conj_mul_self_char]
  by_cases h : Nat.Coprime n (R * k)
  · have hR : Nat.Coprime n R := Nat.Coprime.coprime_dvd_right (dvd_mul_right R k) h
    have hK : Nat.Coprime n k := Nat.Coprime.coprime_dvd_right (dvd_mul_left k R) h
    rw [if_pos hR, if_pos hK, if_pos h, changeLevel_apply_coprime hr ψ₁ hR,
      changeLevel_apply_coprime hr ψ₂ hR, changeLevel_apply_coprime hk θ₁' hK,
      changeLevel_apply_coprime hk θ₂' hK]
    simp only [sideVal, mul_one]
  · rw [if_neg h]
    rcases Nat.coprime_mul_iff_right.not.1 h |> not_and_or.1 with h' | h'
    · rw [if_neg h']; ring
    · rw [if_neg h']; ring

private theorem conductor_prodChar_dvd_mul' {q p : ℕ} [NeZero q] [NeZero p]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ p) :
    (prodChar χ ψ).conductor ∣ χ.conductor * ψ.conductor := by
  have : NeZero (q * p) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne p)⟩
  have h := conductor_mul_dvd_lcm_conductor (changeLevel (dvd_mul_right q p) χ)
    (changeLevel (dvd_mul_left p q) ψ)
  rw [conductor_changeLevel, conductor_changeLevel] at h
  exact h.trans (Nat.lcm_dvd_mul _ _)

/-- The CRT components of a primitive character are primitive. -/
theorem isPrimitive_prodChar_iff {q p : ℕ} [NeZero q] [NeZero p] (hqp : Nat.Coprime q p)
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ p) :
    (prodChar χ ψ).IsPrimitive ↔ χ.IsPrimitive ∧ ψ.IsPrimitive := by
  refine ⟨fun h ↦ ?_, fun h ↦ isPrimitive_prodChar hqp h.1 h.2⟩
  have hd := conductor_prodChar_dvd_mul' χ ψ
  rw [h] at hd
  have h1 := χ.conductor_dvd_level
  have h2 := ψ.conductor_dvd_level
  have hle : χ.conductor * ψ.conductor ∣ q * p := mul_dvd_mul h1 h2
  have heq : χ.conductor * ψ.conductor = q * p := Nat.dvd_antisymm hle hd
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have l1 := Nat.le_of_dvd hq0 h1
  have l2 := Nat.le_of_dvd hp0 h2
  have c1 : χ.conductor = q := by
    by_contra hc
    have : χ.conductor < q := lt_of_le_of_ne l1 hc
    have : χ.conductor * ψ.conductor < q * p :=
      Nat.mul_lt_mul_of_lt_of_le this l2 hp0
    omega
  have c2 : ψ.conductor = p := by
    by_contra hc
    have : ψ.conductor < p := lt_of_le_of_ne l2 hc
    have : χ.conductor * ψ.conductor < q * p :=
      Nat.mul_lt_mul_of_le_of_lt l1 this hq0
    omega
  exact ⟨c1, c2⟩

theorem inv_apply_eq_conj {n : ℕ} (χ : DirichletCharacter ℂ n) (m : ℕ) : χ⁻¹ m = conj (χ m) := by
  rw [show conj (χ m) = star (χ m) from rfl, MulChar.star_apply']

theorem isPrimitive_inv' {n : ℕ} {χ : DirichletCharacter ℂ n} (h : χ.IsPrimitive) :
    χ⁻¹.IsPrimitive := by
  rw [isPrimitive_def, conductor_inv]; exact h

/-- The conductor character `Ξ* = ar χ₁' χ₂' · ar ζ₁ ζ₂ · ar ψ₁ ψ₂ · ar θ₁' θ₂'` at level
`a b L r' k'`. -/
noncomputable def xiStar {a b P₁ P₂ L r' k' : ℕ} (h₁ : P₁ ∣ L) (h₂ : P₂ ∣ L)
    (χ₁' : DirichletCharacter ℂ a) (χ₂' : DirichletCharacter ℂ b)
    (ζ₁ : DirichletCharacter ℂ P₁) (ζ₂ : DirichletCharacter ℂ P₂)
    (ψ₁ ψ₂ : DirichletCharacter ℂ r') (θ₁' θ₂' : DirichletCharacter ℂ k') :
    DirichletCharacter ℂ (a * b * L * r' * k') :=
  prodChar (prodChar (prodChar (prodChar χ₁'⁻¹ χ₂') ((changeLevel h₁ ζ₁)⁻¹ * changeLevel h₂ ζ₂))
    (ψ₁⁻¹ * ψ₂)) (θ₁'⁻¹ * θ₂')

theorem changeLevel_inv_mul_apply {P₁ P₂ L : ℕ} (h₁ : P₁ ∣ L) (h₂ : P₂ ∣ L) (hL : L ∣ P₁ * P₂)
    (ζ₁ : DirichletCharacter ℂ P₁) (ζ₂ : DirichletCharacter ℂ P₂) (n : ℕ) :
    ((changeLevel h₁ ζ₁)⁻¹ * changeLevel h₂ ζ₂) n = conj (ζ₁ n) * ζ₂ n := by
  rw [MulChar.mul_apply, inv_apply_eq_conj]
  by_cases hn : Nat.Coprime n L
  · rw [changeLevel_apply_coprime h₁ ζ₁ hn, changeLevel_apply_coprime h₂ ζ₂ hn]
  · rw [char_natCast_eq_zero _ hn, map_zero, zero_mul]
    -- some prime of `L` divides `n`, hence divides `P₁` or `P₂`
    obtain ⟨p, hp, hpn, hpL⟩ := Nat.Prime.not_coprime_iff_dvd.1 hn
    rcases (Nat.Prime.dvd_mul hp).1 (hpL.trans hL) with h | h
    · have : ¬ Nat.Coprime n P₁ := fun hc ↦ Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpn h hc
      rw [char_natCast_eq_zero _ this, map_zero, zero_mul]
    · have : ¬ Nat.Coprime n P₂ := fun hc ↦ Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpn h hc
      rw [char_natCast_eq_zero _ this, mul_zero]

/-- **Values of `Ξ*`**: `Ξ*(n) = ar{Φ₁(n)} Φ₂(n)`. -/
theorem xiStar_apply {a b P₁ P₂ L r' k' : ℕ} (h₁ : P₁ ∣ L) (h₂ : P₂ ∣ L) (hL : L ∣ P₁ * P₂)
    (χ₁' : DirichletCharacter ℂ a) (χ₂' : DirichletCharacter ℂ b)
    (ζ₁ : DirichletCharacter ℂ P₁) (ζ₂ : DirichletCharacter ℂ P₂)
    (ψ₁ ψ₂ : DirichletCharacter ℂ r') (θ₁' θ₂' : DirichletCharacter ℂ k') (n : ℕ) :
    xiStar h₁ h₂ χ₁' χ₂' ζ₁ ζ₂ ψ₁ ψ₂ θ₁' θ₂' n =
      conj (sideVal χ₁' ζ₁ ψ₁ θ₁' n) * sideVal χ₂' ζ₂ ψ₂ θ₂' n := by
  simp only [xiStar, prodChar_apply, changeLevel_inv_mul_apply h₁ h₂ hL, MulChar.mul_apply,
    inv_apply_eq_conj, sideVal, map_mul]
  ring

/-- **`Ξ*` is primitive** when its five components are. -/
theorem isPrimitive_xiStar {a b P₁ P₂ L r' k' : ℕ} [NeZero a] [NeZero b] [NeZero L] [NeZero r']
    [NeZero k'] (h₁ : P₁ ∣ L) (h₂ : P₂ ∣ L)
    (hab : Nat.Coprime a b) (habL : Nat.Coprime (a * b) L) (hr : Nat.Coprime (a * b * L) r')
    (hk : Nat.Coprime (a * b * L * r') k')
    {χ₁' : DirichletCharacter ℂ a} {χ₂' : DirichletCharacter ℂ b}
    {ζ₁ : DirichletCharacter ℂ P₁} {ζ₂ : DirichletCharacter ℂ P₂}
    {ψ₁ ψ₂ : DirichletCharacter ℂ r'} {θ₁' θ₂' : DirichletCharacter ℂ k'}
    (hχ₁ : χ₁'.IsPrimitive) (hχ₂ : χ₂'.IsPrimitive)
    (hζ : ((changeLevel h₁ ζ₁)⁻¹ * changeLevel h₂ ζ₂).IsPrimitive)
    (hψ : (ψ₁⁻¹ * ψ₂).IsPrimitive) (hθ : (θ₁'⁻¹ * θ₂').IsPrimitive) :
    (xiStar h₁ h₂ χ₁' χ₂' ζ₁ ζ₂ ψ₁ ψ₂ θ₁' θ₂').IsPrimitive := by
  have : NeZero (a * b) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  have : NeZero (a * b * L) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne L)⟩
  have : NeZero (a * b * L * r') := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne r')⟩
  exact isPrimitive_prodChar hk (isPrimitive_prodChar hr (isPrimitive_prodChar habL
    (isPrimitive_prodChar hab (isPrimitive_inv' hχ₁) hχ₂) hζ) hψ) hθ

section outerZeta

variable (q₁ q₂ : ℕ)

/-- `L = q₁⁺ q₂⁺`, the level of `ar ζ₁ ζ₂`. -/
noncomputable def oL : ℕ := qP q₁ q₂ * qP q₂ q₁

theorem oL_ne_zero : oL q₁ q₂ ≠ 0 := mul_ne_zero (qP_ne_zero _ _) (qP_ne_zero _ _)

theorem fac_oL (p : ℕ) : (oL q₁ q₂).factorization p =
    (if 0 < q₂.factorization p ∧ q₂.factorization p < q₁.factorization p then
      q₁.factorization p else 0) +
    (if 0 < q₁.factorization p ∧ q₁.factorization p < q₂.factorization p then
      q₂.factorization p else 0) := by
  rw [oL, Nat.factorization_mul (qP_ne_zero _ _) (qP_ne_zero _ _), Finsupp.add_apply, fac_qP,
    fac_qP]

theorem fac_P₁' (p : ℕ) : (qP q₁ q₂ * qM q₁ q₂).factorization p =
    (if 0 < q₂.factorization p ∧ q₂.factorization p < q₁.factorization p then
      q₁.factorization p else 0) +
    (if q₁.factorization p < q₂.factorization p then q₁.factorization p else 0) := by
  rw [Nat.factorization_mul (qP_ne_zero _ _) (qM_ne_zero _ _), Finsupp.add_apply, fac_qP, fac_qM]

theorem P₁'_dvd_oL : qP q₁ q₂ * qM q₁ q₂ ∣ oL q₁ q₂ := by
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _))
    (oL_ne_zero _ _)]
  intro p
  rw [fac_P₁', fac_oL]
  split_ifs <;> omega

theorem P₂'_dvd_oL : qP q₂ q₁ * qM q₂ q₁ ∣ oL q₁ q₂ := by
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _))
    (oL_ne_zero _ _)]
  intro p
  rw [fac_P₁', fac_oL]
  split_ifs <;> omega

theorem oL_dvd_mul : oL q₁ q₂ ∣ (qP q₁ q₂ * qM q₁ q₂) * (qP q₂ q₁ * qM q₂ q₁) := by
  have h0 := mul_ne_zero (mul_ne_zero (qP_ne_zero q₁ q₂) (qM_ne_zero q₁ q₂))
    (mul_ne_zero (qP_ne_zero q₂ q₁) (qM_ne_zero q₂ q₁))
  rw [← Nat.factorization_le_iff_dvd (oL_ne_zero _ _) h0]
  intro p
  rw [Nat.factorization_mul (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _))
    (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)), Finsupp.add_apply, fac_P₁', fac_P₁', fac_oL]
  split_ifs <;> omega

theorem coprime_oL_R : Nat.Coprime (oL q₁ q₂) (qR q₁ q₂) := by
  rw [coprime_iff_factorization (oL_ne_zero _ _) (qR_ne_zero _ _)]
  intro p
  rw [fac_oL, fac_qR]
  split_ifs <;> omega

/-- **(4.17), the `q⁺`-part**: `ar ζ₁ ζ₂` is primitive mod `q₁⁺ q₂⁺`. -/
theorem isPrimitive_zeta_part {ζ₁ : DirichletCharacter ℂ (qP q₁ q₂ * qM q₁ q₂)}
    {ζ₂ : DirichletCharacter ℂ (qP q₂ q₁ * qM q₂ q₁)} (h₁ : ζ₁.IsPrimitive) (h₂ : ζ₂.IsPrimitive) :
    haveI : NeZero (oL q₁ q₂) := ⟨oL_ne_zero _ _⟩
    ((changeLevel (P₁'_dvd_oL q₁ q₂) ζ₁)⁻¹ * changeLevel (P₂'_dvd_oL q₁ q₂) ζ₂).IsPrimitive := by
  haveI : NeZero (oL q₁ q₂) := ⟨oL_ne_zero _ _⟩
  haveI : NeZero (qP q₁ q₂ * qM q₁ q₂) := ⟨mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)⟩
  haveI : NeZero (qP q₂ q₁ * qM q₂ q₁) := ⟨mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)⟩
  refine isPrimitive_mul_of_factorization fun p _ hpL ↦ ?_
  rw [conductor_inv, conductor_changeLevel, conductor_changeLevel, h₁, h₂, fac_P₁', fac_P₁',
    fac_oL]
  have hpos : 0 < (oL q₁ q₂).factorization p := by
    have hp : p.Prime := by assumption
    exact (hp.dvd_iff_one_le_factorization (oL_ne_zero _ _)).1 hpL
  rw [fac_oL] at hpos
  split_ifs at hpos ⊢ <;> omega

end outerZeta

end Young.Hybrid
