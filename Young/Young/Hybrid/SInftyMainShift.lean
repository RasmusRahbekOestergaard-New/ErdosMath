/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SInftySplit

/-!
# `O₊` = residue part + shifted part (blueprint, Prop. 5.5, Step 8)

Combining character detection (`sum_offPlus_detect`) with the split and shifted `r`-sum
(`sum_r_split`), the `O₊` summand `sInfF g₁ g₂ x y` becomes `mainInfF + shiftInfF`
(`sInfF_eq_add`), for every `g₁, g₂` with `m₂ ≥ 1`. In particular this holds in each term of the
Möbius expansion, so (`sum_offPlus_main_shift`)

`∑_q w(q/Q) qk O₊(qk) = ∑_{g,e} μμ ∑_{x,y} 1[…] mainInfF + ∑_{g,e} μμ ∑_{x,y} 1[…] shiftInfF`.

The residue part carries `w̃^♯(1) P(1) ν_c(1) δ(1)` and no power of `D`; the shifted part carries
`(2D/(k r₀ c Q))^{ε+iy−1}` on the line `Re s = ε`.
-/

open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid

open scoped Classical in
/-- The residue part of the split `r`-sum. -/
noncomputable def rMain (w : YWeight) (Q : ℝ) (k g d B J m₁ m₂ : ℕ) : ℂ :=
  ∑ j ∈ range (J + 2), ∑ r₀ ∈ Icc 1 B, ∑ x ∈ allPrim B,
    if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ Nat.Coprime x.1 (k * g * (m₁ * m₂)) ∧
        ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
      indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) *
        (omega0 (2 * ((m₁ - m₂ : ℕ) : ℝ) / 2 ^ j) : ℂ) *
        ((x.1.totient : ℂ)⁻¹ * (((Q * k / 2 : ℝ) : ℂ) *
          (mellinW (wDual w) 1 * (eProd 1 * nuFac x.1 1 * deltaFac x.1 (k * g * (m₁ * m₂)) 1))))
    else 0

open scoped Classical in
/-- The shifted part of the split `r`-sum. -/
noncomputable def rShift (w : YWeight) (Q ε : ℝ) (k g d B J m₁ m₂ : ℕ) : ℂ :=
  ∑ j ∈ range (J + 2), ∑ r₀ ∈ Icc 1 B, ∑ x ∈ allPrim B,
    if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ Nat.Coprime x.1 (k * g * (m₁ * m₂)) ∧
        ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
      indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) *
        (omega0 (2 * ((m₁ - m₂ : ℕ) : ℝ) / 2 ^ j) : ℂ) *
        ((x.1.totient : ℂ)⁻¹ * (((Q * k / 2 : ℝ) : ℂ) *
          (1 / (2 * Real.pi) * ∫ y : ℝ, mellinW (wDual w) (ε + y * I) *
            ((2 * (((m₁ - m₂ : ℕ) : ℝ) / (k * r₀ * x.1 * Q)) : ℝ) : ℂ) ^ (ε + y * I - 1) *
            zCont x.1 (k * g * (m₁ * m₂)) (ε + y * I))))
    else 0

theorem sum_r_eq_add (w : YWeight) {Q ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {d k g B m₁ m₂ J : ℕ} (hd : d ∣ g) (hg : g ≠ 0) (hk : k ≠ 0) (hm : m₂ < m₁) (hm₂ : 0 < m₂)
    (hB : 4 * ((m₁ - m₂ : ℕ) : ℝ) / (k * Q) ≤ B) (hJ : ((m₁ - m₂ : ℕ) : ℝ) ≤ 2 ^ J) :
    ∑ r ∈ Icc 1 B, ((d * k * r).totient : ℂ)⁻¹ *
        (∑ χ : DirichletCharacter ℂ (d * k * r), χ m₁ * conj (χ m₂)) *
        wInf w Q ((m₁ - m₂ : ℕ) : ℝ) k r =
      rMain w Q k g d B J m₁ m₂ + rShift w Q ε k g d B J m₁ m₂ := by
  rw [sum_r_split w hQ hε hε1 hd hg hk hm hm₂ hB hJ]
  unfold rMain rShift
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r₀ _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  split_ifs
  · ring
  · ring

open scoped Classical in
/-- The residue part of the `O₊` summand. -/
noncomputable def mainInfF (w : YWeight) (Q T : ℝ) (k B J : ℕ) (α : ℕ × ℕ → ℂ) (g₁ g₂ : ℕ)
    (x y : ℕ × ℕ) : ℂ :=
  if mTwo g₁ g₂ x y < mOne g₁ g₂ x y then
    α x * conj (α y) * wHat w T (Real.log (mOne g₁ g₂ x y) - Real.log (mTwo g₁ g₂ x y)) *
      ∑ d ∈ (g₁ * g₂).divisors, (μ d : ℂ) *
        rMain w Q k (g₁ * g₂) d B J (mOne g₁ g₂ x y) (mTwo g₁ g₂ x y)
  else 0

open scoped Classical in
/-- The shifted part of the `O₊` summand. -/
noncomputable def shiftInfF (w : YWeight) (Q T ε : ℝ) (k B J : ℕ) (α : ℕ × ℕ → ℂ) (g₁ g₂ : ℕ)
    (x y : ℕ × ℕ) : ℂ :=
  if mTwo g₁ g₂ x y < mOne g₁ g₂ x y then
    α x * conj (α y) * wHat w T (Real.log (mOne g₁ g₂ x y) - Real.log (mTwo g₁ g₂ x y)) *
      ∑ d ∈ (g₁ * g₂).divisors, (μ d : ℂ) *
        rShift w Q ε k (g₁ * g₂) d B J (mOne g₁ g₂ x y) (mTwo g₁ g₂ x y)
  else 0

theorem mOne_le {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) (g₁ g₂ : ℕ) :
    mOne g₁ g₂ x y ≤ ⌊N⌋₊ * ⌊N⌋₊ := by
  have hb1 : x.1 ≤ ⌊N⌋₊ := (mem_Icc.1 (mem_product.1 (mem_filter.1 hx).1).1).2
  have hb2 : y.2 ≤ ⌊N⌋₊ := (mem_Icc.1 (mem_product.1 (mem_filter.1 hy).1).2).2
  exact Nat.mul_le_mul ((Nat.div_le_self _ _).trans hb1) ((Nat.div_le_self _ _).trans hb2)

/-- **The `O₊` summand splits** into its residue and shifted parts, for `g₁, g₂ ≥ 1` with
`m₂ ≥ 1`, when `B ≥ 4⌊N⌋²/(kQ)` and `2^J ≥ ⌊N⌋²`. -/
theorem sInfF_eq_add (w : YWeight) {Q T N ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {k B J : ℕ} (hk : k ≠ 0) (α : ℕ × ℕ → ℂ)
    (hB : 4 * ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) / (k * Q) ≤ B) (hJ : ⌊N⌋₊ * ⌊N⌋₊ ≤ 2 ^ J)
    {g₁ g₂ : ℕ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N)
    (hm₂ : 0 < mTwo g₁ g₂ x y) :
    sInfF w Q T k B α g₁ g₂ x y =
      mainInfF w Q T k B J α g₁ g₂ x y + shiftInfF w Q T ε k B J α g₁ g₂ x y := by
  unfold sInfF mainInfF shiftInfF
  split_ifs with hm
  · rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun d hd ↦ ?_
    rw [← mul_add]
    congr 1
    have hDle : mOne g₁ g₂ x y - mTwo g₁ g₂ x y ≤ ⌊N⌋₊ * ⌊N⌋₊ :=
      (Nat.sub_le _ _).trans (mOne_le hx hy g₁ g₂)
    have hDle' : ((mOne g₁ g₂ x y - mTwo g₁ g₂ x y : ℕ) : ℝ) ≤ ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast hDle
    have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    refine (sum_r_eq_add w hQ hε hε1 (Nat.dvd_of_mem_divisors hd)
      (mul_ne_zero hg₁ hg₂) hk hm hm₂ (le_trans ?_ hB) ?_)
    · gcongr
    · have : ((mOne g₁ g₂ x y - mTwo g₁ g₂ x y : ℕ) : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) := by
        exact_mod_cast hDle.trans hJ
      simpa using this
  · ring

open scoped Classical in
/-- **`O₊` = residue part + shifted part**, after the Möbius expansion of the gcds. -/
theorem sum_offPlus_main_shift (w : YWeight) {Q T N ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε)
    (hε1 : ε < 1) {k B J : ℕ} (hk : k ≠ 0) (α : ℕ × ℕ → ℂ)
    (hα : ∀ x, ¬ Nat.Coprime (x.1 * x.2) k → α x = 0) (hNB : ⌊N⌋₊ * ⌊N⌋₊ ≤ B)
    (hB : 4 * ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) / (k * Q) ≤ B) (hJ : ⌊N⌋₊ * ⌊N⌋₊ ≤ 2 ^ J) :
    ∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) * offPlus w T N (q * k) α =
      (∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
        (μ e₁ : ℂ) * (μ e₂ : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then
            mainInfF w Q T k B J α g₁ g₂ x y else 0) +
      (∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
        (μ e₁ : ℂ) * (μ e₂ : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then
            shiftInfF w Q T ε k B J α g₁ g₂ x y else 0) := by
  rw [sum_offPlus_detect w hQ hk α hα hNB]
  simp only [← sum_add_distrib, ← mul_add]
  refine sum_congr rfl fun g₁ hg₁ ↦ sum_congr rfl fun g₂ hg₂ ↦ sum_congr rfl fun e₁ _ ↦
    sum_congr rfl fun e₂ _ ↦ ?_
  congr 1
  refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
  split_ifs with hdiv
  · have hg₁0 : g₁ ≠ 0 := by have := (mem_Icc.1 hg₁).1; omega
    have hg₂0 : g₂ ≠ 0 := by have := (mem_Icc.1 hg₂).1; omega
    have hm₂ : 0 < mTwo g₁ g₂ x y := by
      obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
      obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
      unfold mTwo
      refine Nat.mul_pos (Nat.div_pos ?_ (Nat.pos_of_ne_zero hg₁0))
        (Nat.div_pos ?_ (Nat.pos_of_ne_zero hg₂0))
      · exact (Nat.le_of_dvd hy1 ((Dvd.intro e₁ rfl).trans hdiv.2.1))
      · exact (Nat.le_of_dvd hx2 ((Dvd.intro e₂ rfl).trans hdiv.2.2.1))
    exact sInfF_eq_add w hQ hε hε1 hk α hB hJ hg₁0 hg₂0 hx hy hm₂
  · ring

end Young.Hybrid
