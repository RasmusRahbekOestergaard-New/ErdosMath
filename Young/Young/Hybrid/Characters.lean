/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# Products of primitive characters to coprime moduli

For `χ` primitive mod `q` and `ψ` primitive mod `p` with `(q, p) = 1`, the character
`prodChar χ ψ` mod `qp` takes the values `χ(n) ψ(n)`, is primitive (`isPrimitive_prodChar`),
and determines `χ` and `ψ` (`prodChar_injective_left`).  Also: there are at least `p - 2`
primitive characters mod a prime `p` (`card_primitive_prime_ge`).
-/

open Finset

namespace Young.Hybrid

/-- The character `n ↦ χ(n) ψ(n)` mod `qp`. -/
noncomputable def prodChar {q p : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ p) :
    DirichletCharacter ℂ (q * p) :=
  DirichletCharacter.changeLevel (dvd_mul_right q p) χ *
    DirichletCharacter.changeLevel (dvd_mul_left p q) ψ

theorem char_natCast_eq_zero {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ}
    (h : ¬ Nat.Coprime n q) : χ n = 0 :=
  MulChar.map_nonunit χ (fun hu ↦ h ((ZMod.isUnit_iff_coprime n q).1 hu))

theorem prodChar_apply {q p : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ p)
    (n : ℕ) : prodChar χ ψ n = χ n * ψ n := by
  by_cases hn : Nat.Coprime n (q * p)
  · have hc : IsCoprime (n : ℤ) ((q * p : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hn
    have e1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (dvd_mul_right q p) hc
    have e2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ (dvd_mul_left p q) hc
    simp only [Int.cast_natCast] at e1 e2
    rw [prodChar, MulChar.mul_apply, e1, e2]
  · rw [char_natCast_eq_zero _ hn]
    rcases Nat.coprime_mul_iff_right.not.1 hn |> not_and_or.1 with h | h
    · rw [char_natCast_eq_zero χ h, zero_mul]
    · rw [char_natCast_eq_zero ψ h, mul_zero]

theorem conductor_prodChar_dvd {q p : ℕ} [NeZero q] [NeZero p] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ p) :
    χ.conductor ∣ (prodChar χ ψ).conductor.lcm ψ.conductor := by
  have : NeZero (q * p) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne p)⟩
  have e : DirichletCharacter.changeLevel (dvd_mul_right q p) χ =
      prodChar χ ψ * (DirichletCharacter.changeLevel (dvd_mul_left p q) ψ)⁻¹ := by
    rw [prodChar, mul_inv_cancel_right]
  have h := DirichletCharacter.conductor_mul_dvd_lcm_conductor (prodChar χ ψ)
    (DirichletCharacter.changeLevel (dvd_mul_left p q) ψ)⁻¹
  rw [← e, DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_inv,
    DirichletCharacter.conductor_changeLevel] at h
  exact h

theorem prodChar_comm_apply {q p : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ p)
    (n : ℕ) : prodChar ψ χ n = prodChar χ ψ n := by
  rw [prodChar_apply, prodChar_apply, mul_comm]

/-- **The product of primitive characters to coprime moduli is primitive.** -/
theorem isPrimitive_prodChar {q p : ℕ} [NeZero q] [NeZero p] (hqp : Nat.Coprime q p)
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ p} (hχ : χ.IsPrimitive)
    (hψ : ψ.IsPrimitive) : (prodChar χ ψ).IsPrimitive := by
  have : NeZero (q * p) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne p)⟩
  set d := (prodChar χ ψ).conductor with hd
  have hdvd : d ∣ q * p := DirichletCharacter.conductor_dvd_level _
  have h1 : q ∣ d.lcm p := by
    have := conductor_prodChar_dvd χ ψ
    rwa [hχ, hψ] at this
  -- `ψ`'s side: compare with `prodChar ψ χ` at level `p * q`
  have h2 : p ∣ d := by
    have : NeZero (p * q) := ⟨mul_ne_zero (NeZero.ne p) (NeZero.ne q)⟩
    have hc := conductor_prodChar_dvd ψ χ
    rw [hχ, hψ] at hc
    -- the conductors of `prodChar ψ χ` and `prodChar χ ψ` agree
    have hsame : (prodChar ψ χ).conductor = d := by
      have e : prodChar ψ χ = DirichletCharacter.changeLevel (dvd_of_eq (mul_comm q p))
          (prodChar χ ψ) := by
        ext u
        have hu : Nat.Coprime (u : ZMod (p * q)).val (p * q) :=
          (ZMod.isUnit_iff_coprime _ _).1 (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
        have key : ∀ (Φ : DirichletCharacter ℂ (p * q)), Φ u = Φ ((u : ZMod (p * q)).val) := by
          intro Φ; rw [ZMod.natCast_zmod_val]
        rw [key, key, prodChar_comm_apply]
        have hc' : IsCoprime ((u : ZMod (p * q)).val : ℤ) ((p * q : ℕ) : ℤ) :=
          Nat.isCoprime_iff_coprime.2 hu
        have := DirichletCharacter.changeLevel_eq_cast_of_dvd' (prodChar χ ψ)
          (dvd_of_eq (mul_comm q p)) hc'
        simp only [Int.cast_natCast] at this
        rw [this]
      rw [e, DirichletCharacter.conductor_changeLevel]
    rw [hsame] at hc
    exact hqp.symm.dvd_of_dvd_mul_right (hc.trans (Nat.lcm_dvd_mul d q))
  have h1' : q ∣ d := hqp.dvd_of_dvd_mul_right (h1.trans (Nat.lcm_dvd_mul d p))
  exact Nat.dvd_antisymm hdvd (hqp.mul_dvd_of_dvd_of_dvd h1' h2)

/-- The values `χ(n) ψ(n)` determine `χ`. -/
theorem eq_left_of_mul_eq {q p : ℕ} [NeZero q] (hqp : Nat.Coprime q p)
    {χ χ' : DirichletCharacter ℂ q} {ψ ψ' : DirichletCharacter ℂ p}
    (h : ∀ n : ℕ, χ n * ψ n = χ' n * ψ' n) : χ = χ' := by
  ext u
  set a := (u : ZMod q).val
  obtain ⟨z, hz⟩ := Nat.chineseRemainder hqp a 1
  have hzq : (z : ZMod q) = u := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hz.1, ZMod.natCast_zmod_val]
  have hzp : (z : ZMod p) = 1 := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hz.2, Nat.cast_one]
  have := h z
  rwa [hzq, hzp, map_one, map_one, mul_one, mul_one] at this

theorem prodChar_injective_left {q p : ℕ} [NeZero q] (hqp : Nat.Coprime q p)
    (ψ : DirichletCharacter ℂ p) {χ χ' : DirichletCharacter ℂ q}
    (h : prodChar χ ψ = prodChar χ' ψ) : χ = χ' :=
  eq_left_of_mul_eq hqp fun n ↦ by rw [← prodChar_apply, ← prodChar_apply, h]

/-- A non-principal character to a prime modulus is primitive. -/
theorem isPrimitive_of_ne_one {p : ℕ} (hp : p.Prime) {ψ : DirichletCharacter ℂ p} (h : ψ ≠ 1) :
    ψ.IsPrimitive := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases hp.eq_one_or_self_of_dvd _ (DirichletCharacter.conductor_dvd_level ψ) with h1 | h1
  · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.2 h1) h
  · exact h1

open scoped Classical in
/-- There are at least `p - 2` primitive characters mod a prime `p`. -/
theorem card_primitive_prime_ge {p : ℕ} (hp : p.Prime) :
    (p : ℝ) - 2 ≤ ((univ : Finset (DirichletCharacter ℂ p)).filter (·.IsPrimitive)).card := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ p
  rw [Nat.card_eq_fintype_card, Nat.totient_prime hp] at h
  have hsub : (univ : Finset (DirichletCharacter ℂ p)).erase 1 ⊆
      (univ : Finset (DirichletCharacter ℂ p)).filter (·.IsPrimitive) := by
    intro ψ hψ
    rw [mem_erase] at hψ
    exact mem_filter.2 ⟨mem_univ _, isPrimitive_of_ne_one hp hψ.1⟩
  have hc := card_le_card hsub
  rw [card_erase_of_mem (mem_univ _), card_univ, h] at hc
  have : (((p - 1 - 1 : ℕ)) : ℝ) ≥ (p : ℝ) - 2 := by
    have := hp.two_le
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; linarith
  exact this.le.trans (by exact_mod_cast hc)

open scoped Classical in
/-- There are at most `p` characters mod `p`. -/
theorem card_primitive_le_self {p : ℕ} [NeZero p] :
    (((univ : Finset (DirichletCharacter ℂ p)).filter (·.IsPrimitive)).card : ℝ) ≤ p := by
  have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ p
  rw [Nat.card_eq_fintype_card] at h
  have := card_le_univ ((univ : Finset (DirichletCharacter ℂ p)).filter (·.IsPrimitive))
  rw [h] at this
  exact_mod_cast this.trans (Nat.totient_le p)

end Young.Hybrid
