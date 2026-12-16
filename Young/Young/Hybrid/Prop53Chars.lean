/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.CharDetect
import Young.Hybrid.CharDecomp
import Young.Hybrid.ConductorSplit
import Young.Hybrid.Orthogonality

/-!
# The characters of `S_{≤Y}` (blueprint, Prop. 5.3, first step)

Write `q = r_k q'` with `r_k = kPart q k` and `q' = kCompl q k`. By CRT each `ψ mod qk` is `θχ`
with `θ mod r_k k` and `χ mod q'`, and `χ` is the lift of a unique primitive `χ*` mod a divisor
`q'* ∣ q'`. The size of `ψ` is `charSize ψ = q'* r_k`.

* `gcd_conductor_prodChar`: `(cond(θχ), q') = cond χ` when the levels are coprime.
* `charSize_eq`: `charSize (θχ) = cond χ · r_k`.
* `sum_small_eq`: `∑_{ψ mod qk, size ≤ Y} F(ψ) = ∑_θ ∑_{q'* ∣ q'} ∑*_{χ* mod q'*} 1[q'* r_k ≤ Y] F(θ χ*)`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid

theorem conductor_prodChar_comm {q p : ℕ} [NeZero q] [NeZero p] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ p) : (prodChar ψ χ).conductor = (prodChar χ ψ).conductor := by
  have : NeZero (p * q) := ⟨mul_ne_zero (NeZero.ne p) (NeZero.ne q)⟩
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

theorem conductor_prodChar_dvd_mul {q p : ℕ} [NeZero q] [NeZero p] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ p) :
    (prodChar χ ψ).conductor ∣ χ.conductor * ψ.conductor := by
  have : NeZero (q * p) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne p)⟩
  have h := DirichletCharacter.conductor_mul_dvd_lcm_conductor
    (DirichletCharacter.changeLevel (dvd_mul_right q p) χ)
    (DirichletCharacter.changeLevel (dvd_mul_left p q) ψ)
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel] at h
  exact h.trans (Nat.lcm_dvd_mul _ _)

/-- **`(cond(θχ), q') = cond χ`** for `θ mod A`, `χ mod q'` with `(A, q') = 1`. -/
theorem gcd_conductor_prodChar {A B : ℕ} [NeZero A] [NeZero B] (hAB : Nat.Coprime A B)
    (θ : DirichletCharacter ℂ A) (χ : DirichletCharacter ℂ B) :
    Nat.gcd (prodChar θ χ).conductor B = χ.conductor := by
  have hθ : θ.conductor ∣ A := θ.conductor_dvd_level
  have hχ : χ.conductor ∣ B := χ.conductor_dvd_level
  have hcop : Nat.Coprime χ.conductor θ.conductor :=
    (hAB.coprime_dvd_left hθ).coprime_dvd_right hχ |>.symm
  apply Nat.dvd_antisymm
  · have h1 := conductor_prodChar_dvd_mul θ χ
    have h2 : Nat.gcd (prodChar θ χ).conductor B ∣ Nat.gcd (θ.conductor * χ.conductor) B :=
      Nat.gcd_dvd_gcd_of_dvd_left _ h1
    rw [Nat.Coprime.gcd_mul_left_cancel _ (hAB.coprime_dvd_left hθ),
      Nat.gcd_eq_left hχ] at h2
    exact h2
  · refine Nat.dvd_gcd ?_ hχ
    have h := conductor_prodChar_dvd χ θ
    rw [conductor_prodChar_comm] at h
    exact hcop.dvd_of_dvd_mul_right (h.trans (Nat.lcm_dvd_mul _ _))

theorem coprime_kPart_mul_kCompl (q k : ℕ) : Nat.Coprime (kPart q k * k) (kCompl q k) :=
  Nat.Coprime.mul_left (kPart_coprime_kCompl q k) (kCompl_coprime q k).symm

theorem kPart_mul_mul_kCompl {q : ℕ} (hq : q ≠ 0) (k : ℕ) :
    kPart q k * k * kCompl q k = q * k := by
  rw [mul_right_comm, kPart_mul_kCompl hq]

theorem kCompl_ne_zero {q : ℕ} (hq : q ≠ 0) (k : ℕ) : kCompl q k ≠ 0 := fun h ↦ hq (by
  rw [← kPart_mul_kCompl hq k, h, mul_zero])

/-- Transport of a character along an equality of levels. -/
noncomputable def castChar {m n : ℕ} (h : m = n) (ψ : DirichletCharacter ℂ m) :
    DirichletCharacter ℂ n := h ▸ ψ

@[simp] theorem castChar_apply {m n : ℕ} (h : m = n) (ψ : DirichletCharacter ℂ m) (a : ℕ) :
    castChar h ψ a = ψ a := by subst h; rfl

@[simp] theorem conductor_castChar {m n : ℕ} (h : m = n) (ψ : DirichletCharacter ℂ m) :
    (castChar h ψ).conductor = ψ.conductor := by subst h; rfl

theorem sum_castChar {m n : ℕ} (h : m = n) {β : Type*} [AddCommMonoid β]
    (F : DirichletCharacter ℂ n → β) : ∑ ψ, F ψ = ∑ ψ, F (castChar h ψ) := by
  subst h; rfl

/-- **The size of `θχ`** is `cond χ · r_k`. -/
theorem charSize_eq {q k : ℕ} (hq : q ≠ 0) (hk : k ≠ 0)
    (θ : DirichletCharacter ℂ (kPart q k * k)) (χ : DirichletCharacter ℂ (kCompl q k)) :
    haveI : NeZero (kPart q k * k) := ⟨mul_ne_zero (kPart_pos q k).ne' hk⟩
    haveI : NeZero (kCompl q k) := ⟨kCompl_ne_zero hq k⟩
    charSize (castChar (kPart_mul_mul_kCompl hq k) (prodChar θ χ)) = χ.conductor * kPart q k := by
  have : NeZero (kPart q k * k) := ⟨mul_ne_zero (kPart_pos q k).ne' hk⟩
  have : NeZero (kCompl q k) := ⟨kCompl_ne_zero hq k⟩
  rw [charSize, conductor_castChar, gcd_conductor_prodChar (coprime_kPart_mul_kCompl q k)]

open scoped Classical in
/-- **The characters of `S_{≤Y}`**: for `q, k ≥ 1`,
`∑_{ψ mod qk, size ψ ≤ Y} F(ψ) = ∑_{θ mod r_k k} ∑_{q'* ∣ q'} ∑*_{χ* mod q'*} 1[q'* r_k ≤ Y] F(θ χ*)`,
where `χ*` is lifted to level `q'`. -/
theorem sum_small_eq {q k : ℕ} (hq : q ≠ 0) (hk : k ≠ 0) (Y : ℝ) {β : Type*} [AddCommMonoid β]
    (F : DirichletCharacter ℂ (q * k) → β) :
    haveI : NeZero (kPart q k * k) := ⟨mul_ne_zero (kPart_pos q k).ne' hk⟩
    ∑ ψ with (charSize ψ : ℝ) ≤ Y, F ψ =
      ∑ θ : DirichletCharacter ℂ (kPart q k * k), ∑ x ∈ primSigma (kCompl q k),
        if ((x.1 * kPart q k : ℕ) : ℝ) ≤ Y then
          F (castChar (kPart_mul_mul_kCompl hq k) (prodChar θ (liftChar (kCompl q k) x)))
        else 0 := by
  have : NeZero (kPart q k * k) := ⟨mul_ne_zero (kPart_pos q k).ne' hk⟩
  have : NeZero (kCompl q k) := ⟨kCompl_ne_zero hq k⟩
  rw [sum_filter, sum_castChar (kPart_mul_mul_kCompl hq k),
    sum_prodChar (coprime_kPart_mul_kCompl q k)]
  refine sum_congr rfl fun θ _ ↦ ?_
  rw [sum_char_eq_sum_primitive]
  refine sum_congr rfl fun x hx ↦ ?_
  have hx' := mem_primSigma.1 hx
  rw [charSize_eq hq hk, conductor_liftChar hx'.1.1 hx'.2]

theorem lam1_castChar_prodChar {m A B : ℕ} (h : A * B = m) (θ : DirichletCharacter ℂ A)
    (χ : DirichletCharacter ℂ B) (t : ℝ) (p : ℕ × ℕ) :
    lam1 (castChar h (prodChar θ χ)) t p = lam1 θ t p * (χ p.1 * conj (χ p.2)) := by
  simp only [lam1, castChar_apply, prodChar_apply, map_mul]
  ring

open scoped Classical in
/-- **The `θ`-sum**: orthogonality mod `A` with the coefficients `α_x χ(x₁) \bar χ(x₂)`. -/
theorem sum_theta_norm_sq {m A B : ℕ} [NeZero A] (h : A * B = m) (χ : DirichletCharacter ℂ B)
    (N t : ℝ) (α : ℕ × ℕ → ℂ) :
    ((∑ θ : DirichletCharacter ℂ A,
        ‖∑ p ∈ pairs N, α p * lam1 (castChar h (prodChar θ χ)) t p‖ ^ 2 : ℝ) : ℂ) =
      (A.totient : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
        if Nat.Coprime (y.1 * x.2) A ∧ ((x.1 * y.2 : ℕ) : ZMod A) = (y.1 * x.2 : ℕ) then
          (α x * (χ x.1 * conj (χ x.2))) * conj (α y * (χ y.1 * conj (χ y.2))) *
            Complex.exp ((t * (Real.log (x.1 * y.2 : ℕ) - Real.log (y.1 * x.2 : ℕ)) : ℝ) *
              Complex.I)
        else 0 := by
  rw [← sum_norm_sq_lam1 (m := A) N t fun p ↦ α p * (χ p.1 * conj (χ p.2))]
  congr 1
  refine sum_congr rfl fun θ _ ↦ ?_
  congr 2
  refine sum_congr rfl fun p _ ↦ ?_
  rw [lam1_castChar_prodChar]
  ring

end Young.Hybrid
