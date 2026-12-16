/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SInftyGcd

/-!
# Character detection in `O₊` (blueprint, Prop. 5.5, Step 6)

After the divisor switch (`sum_offPlus_eq`), the pair `(x, y)` enters through
`m₁ = a₁b₂/g`, `m₂ = a₂b₁/g` and the condition `dkr ∣ D = m₁ − m₂`. Since `(m₁, m₂) = 1`, the
condition is detected exactly by all characters mod `ℓ = dkr`, with no coprimality side terms:
`1[ℓ ∣ m₁ − m₂] = φ(ℓ)⁻¹ ∑_{χ mod ℓ} χ(m₁) \bar χ(m₂)` (`dvd_sub_detect`).

With `g₁ = (a₁, a₂)`, `g₂ = (b₁, b₂)` we have `g = g₁g₂`, `m₁ = (a₁/g₁)(b₂/g₂)` and
`m₂ = (a₂/g₁)(b₁/g₂)` (`crossGcd_eq`, `cross_div_eq`). The summand of `O₊` is then a function
`sInfF g₁ g₂ x y` of the gcds, evaluated at the true gcds (`offPlus_summand_eq`), and the Möbius
step of `SInftyGcd` frees `g₁, g₂` from `x, y` (`sum_offPlus_detect`).
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid

/-- `m₁ = (a₁/g₁)(b₂/g₂)`. -/
def mOne (g₁ g₂ : ℕ) (x y : ℕ × ℕ) : ℕ := (x.1 / g₁) * (y.2 / g₂)

/-- `m₂ = (a₂/g₁)(b₁/g₂)`. -/
def mTwo (g₁ g₂ : ℕ) (x y : ℕ × ℕ) : ℕ := (y.1 / g₁) * (x.2 / g₂)

/-- **Exact character detection**: for coprime `m₂ < m₁` and `ℓ ≠ 0`,
`1[ℓ ∣ m₁ − m₂] = φ(ℓ)⁻¹ ∑_{χ mod ℓ} χ(m₁) \bar χ(m₂)`. -/
theorem dvd_sub_detect {m₁ m₂ ℓ : ℕ} (hc : Nat.Coprime m₁ m₂) (hlt : m₂ < m₁) (hℓ : ℓ ≠ 0) :
    (if ℓ ∣ m₁ - m₂ then (1 : ℂ) else 0) =
      (ℓ.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ ℓ, χ m₁ * conj (χ m₂) := by
  have : NeZero ℓ := ⟨hℓ⟩
  have hφ : (ℓ.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero hℓ)).ne'
  rw [sum_char_mul_conj]
  have hiff : ℓ ∣ m₁ - m₂ ↔ Nat.Coprime m₂ ℓ ∧ (m₁ : ZMod ℓ) = m₂ := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · set e := Nat.gcd m₂ ℓ
        have h1 : e ∣ m₁ - m₂ := (Nat.gcd_dvd_right _ _).trans h
        have h2 : e ∣ m₂ := Nat.gcd_dvd_left _ _
        have h3 : e ∣ m₁ := by
          have := Nat.dvd_add h1 h2
          rwa [Nat.sub_add_cancel hlt.le] at this
        have : e ∣ Nat.gcd m₁ m₂ := Nat.dvd_gcd h3 h2
        rw [hc] at this
        exact Nat.dvd_one.1 this
      · exact ((ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.modEq_iff_dvd' hlt.le).2 h)).symm
    · rintro ⟨-, h⟩
      exact (Nat.modEq_iff_dvd' hlt.le).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 h.symm)
  by_cases h : ℓ ∣ m₁ - m₂
  · rw [if_pos h, if_pos (hiff.1 h), inv_mul_cancel₀ hφ]
  · rw [if_neg h, if_neg (fun h' ↦ h (hiff.2 h')), mul_zero]

theorem crossGcd_eq {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    crossGcd x y = Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 := by
  obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
  exact gcd_mul_cross (by omega) (by omega) (by omega) (by omega) (coprime_of_mem_pairs hx)
    (coprime_of_mem_pairs hy)

theorem cross_div_eq {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    (x.1 * y.2) / crossGcd x y = mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y ∧
      (y.1 * x.2) / crossGcd x y = mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y := by
  rw [crossGcd_eq hx hy]
  refine ⟨Nat.mul_div_mul_comm (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _), ?_⟩
  rw [Nat.mul_div_mul_comm (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)]
  rfl

theorem crossGcd_pos {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    0 < crossGcd x y := by
  obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
  exact Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hy1 hx2)

theorem coprime_mOne_mTwo {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    Nat.Coprime (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
      (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) := by
  obtain ⟨h1, h2⟩ := cross_div_eq hx hy
  rw [← h1, ← h2]
  exact Nat.coprime_div_gcd_div_gcd (crossGcd_pos hx hy)

theorem cross_eq_mul {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    x.1 * y.2 = crossGcd x y * mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y ∧
      y.1 * x.2 = crossGcd x y * mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y := by
  obtain ⟨h1, h2⟩ := cross_div_eq hx hy
  rw [← h1, ← h2]
  exact ⟨(Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm⟩

open scoped Classical in
/-- **The `O₊` summand as a function of the gcds `g₁, g₂`**, after character detection of
`dkr ∣ m₁ − m₂`, with `r ≤ B`. -/
noncomputable def sInfF (w : YWeight) (Q T : ℝ) (k B : ℕ) (α : ℕ × ℕ → ℂ) (g₁ g₂ : ℕ)
    (x y : ℕ × ℕ) : ℂ :=
  if mTwo g₁ g₂ x y < mOne g₁ g₂ x y then
    α x * conj (α y) *
      wHat w T (Real.log (mOne g₁ g₂ x y) - Real.log (mTwo g₁ g₂ x y)) *
        ∑ d ∈ (g₁ * g₂).divisors, (μ d : ℂ) * ∑ r ∈ Icc 1 B,
          ((d * k * r).totient : ℂ)⁻¹ *
            (∑ χ : DirichletCharacter ℂ (d * k * r),
              χ (mOne g₁ g₂ x y) * conj (χ (mTwo g₁ g₂ x y))) *
            ((w.w ((((mOne g₁ g₂ x y - mTwo g₁ g₂ x y : ℕ) : ℝ) / (k * r)) / Q) : ℂ) *
              ((((mOne g₁ g₂ x y - mTwo g₁ g₂ x y : ℕ) : ℝ) / (k * r) * k : ℝ) : ℂ))
  else 0

open scoped Classical in
/-- **The `O₊` summand at the true gcds**, for any `B ≥ ⌊N⌋²`. -/
theorem offPlus_summand_eq (w : YWeight) {Q T N : ℝ} {k B : ℕ} (hk : k ≠ 0) (α : ℕ × ℕ → ℂ)
    (hNB : ⌊N⌋₊ * ⌊N⌋₊ ≤ B) {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    (if y.1 * x.2 < x.1 * y.2 then
        α x * conj (α y) * wHat w T (logRatio x y) *
          ∑ d ∈ (crossGcd x y).divisors, (μ d : ℂ) *
            ∑ r ∈ (crossDiff x y).divisors with d * k * r ∣ crossDiff x y,
              (w.w (((crossDiff x y / (k * r) : ℕ) : ℝ) / Q) : ℂ) *
                ((crossDiff x y / (k * r) * k : ℕ) : ℂ)
      else 0) =
      sInfF w Q T k B α (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y := by
  obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
  unfold sInfF
  rw [← crossGcd_eq hx hy]
  have hg := crossGcd_pos hx hy
  obtain ⟨e1, e2⟩ := cross_eq_mul hx hy
  set g := crossGcd x y
  set m₁ := mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y
  set m₂ := mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y
  have hD : crossDiff x y = m₁ - m₂ := by
    unfold crossDiff
    obtain ⟨h1, h2⟩ := cross_div_eq hx hy
    rw [h1, h2]
  have hlt : y.1 * x.2 < x.1 * y.2 ↔ m₂ < m₁ := by
    rw [e1, e2]; exact Nat.mul_lt_mul_left hg
  by_cases h : m₂ < m₁
  swap
  · rw [if_neg (fun h' ↦ h (hlt.1 h')), if_neg h]
  rw [if_pos (hlt.2 h), if_pos h]
  have hm₂ : 0 < m₂ := by
    have : 0 < y.1 * x.2 := Nat.mul_pos hy1 hx2
    rw [e2] at this; exact Nat.pos_of_mul_pos_left this
  have hlog : logRatio x y = Real.log m₁ - Real.log m₂ := by
    unfold logRatio
    rw [e1, e2]; push_cast
    rw [Real.log_mul (by exact_mod_cast hg.ne') (by exact_mod_cast (hm₂.trans h).ne'),
      Real.log_mul (by exact_mod_cast hg.ne') (by exact_mod_cast hm₂.ne')]
    ring
  rw [hlog, hD]
  congr 1
  refine sum_congr rfl fun d hd ↦ ?_
  congr 1
  have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hd)
  have hD0 : m₁ - m₂ ≠ 0 := by omega
  have hB : m₁ - m₂ ≤ B := by
    refine le_trans ?_ hNB
    have hm1 : m₁ ≤ x.1 * y.2 := by rw [e1]; exact Nat.le_mul_of_pos_left _ hg
    have hb1 : x.1 ≤ ⌊N⌋₊ := (mem_Icc.1 (mem_product.1 (mem_filter.1 hx).1).1).2
    have hb2 : y.2 ≤ ⌊N⌋₊ := (mem_Icc.1 (mem_product.1 (mem_filter.1 hy).1).2).2
    exact (Nat.sub_le _ _).trans (hm1.trans (Nat.mul_le_mul hb1 hb2))
  rw [sum_filter]
  rw [← sum_subset (s₁ := (m₁ - m₂).divisors) (s₂ := Icc 1 B)]
  · refine sum_congr rfl fun r hr ↦ ?_
    have hr0 : r ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hr)
    have hℓ : d * k * r ≠ 0 := mul_ne_zero (mul_ne_zero hd0 hk) hr0
    rw [← mul_assoc, ← dvd_sub_detect
      (coprime_mOne_mTwo hx hy) h hℓ]
    split_ifs with hdiv
    · have hkr : k * r ∣ m₁ - m₂ := (Dvd.intro_left d (by ring)).trans hdiv
      have hc : (((m₁ - m₂) / (k * r) : ℕ) : ℝ) = ((m₁ - m₂ : ℕ) : ℝ) / (k * r) := by
        rw [Nat.cast_div hkr (by positivity)]; push_cast; ring
      have hcC : (((m₁ - m₂) / (k * r) : ℕ) : ℂ) = ((m₁ - m₂ : ℕ) : ℂ) / (k * r) := by
        rw [Nat.cast_div hkr (by positivity)]; push_cast; ring
      push_cast
      rw [hc, hcC]
      push_cast
      field_simp
    · ring
  · intro r hr
    exact mem_Icc.2 ⟨Nat.pos_of_mem_divisors hr,
      (Nat.divisor_le hr).trans hB⟩
  · intro r _ hr
    have : ¬ d * k * r ∣ m₁ - m₂ := fun hdiv ↦
      hr (Nat.mem_divisors.2 ⟨(Dvd.intro_left (d * k) rfl).trans hdiv, hD0⟩)
    have hℓ : d * k * r ≠ 0 := by
      have := (mem_Icc.1 ‹r ∈ Icc 1 _›).1
      exact mul_ne_zero (mul_ne_zero hd0 hk) (by omega)
    rw [← mul_assoc, ← dvd_sub_detect
      (coprime_mOne_mTwo hx hy) h hℓ, if_neg this]
    ring

open scoped Classical in
/-- **`O₊` after character detection, with the gcds freed**: under the coprimality reduction,
`∑_q w(q/Q) qk O₊(qk) = ∑_{g₁,g₂,e₁,e₂} μ(e₁)μ(e₂) ∑_{x,y} 1[g₁e₁ ∣ a₁, a₂; g₂e₂ ∣ b₁, b₂]
  sInfF(g₁, g₂, x, y)`. -/
theorem sum_offPlus_detect (w : YWeight) {Q T N : ℝ} (hQ : 0 < Q) {k B : ℕ} (hk : k ≠ 0)
    (α : ℕ × ℕ → ℂ) (hα : ∀ x, ¬ Nat.Coprime (x.1 * x.2) k → α x = 0)
    (hNB : ⌊N⌋₊ * ⌊N⌋₊ ≤ B) :
    ∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) * offPlus w T N (q * k) α =
      ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
        (μ e₁ : ℂ) * (μ e₂ : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then
            sInfF w Q T k B α g₁ g₂ x y
          else 0 := by
  rw [sum_offPlus_eq w hQ hk α hα, ← sum_pairs_gcd_eq N
    (fun g₁ g₂ x y ↦ sInfF w Q T k B α g₁ g₂ x y)]
  exact sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ offPlus_summand_eq w hk α hNB hx hy

end Young.Hybrid
