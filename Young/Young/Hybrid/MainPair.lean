/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SInftyMainShift
import Young.Hybrid.Prop53Final

/-!
# The two residue terms as pair sums (blueprint, Section 5.5)

Both residue terms, `S^{(0)}_{≤Y}` (`smallPart … mainF`) and the residue part of `O₊`
(`mainInfF`), are written as `Q k w̃(1) P(1) Σ_{x,y} α_x \bar α_y W(log(a₁b₂/a₂b₁)) A(x, y)` with
explicit per-pair weights `aSmall` and `aInf`, built from the common kernel
`κ₀(c, K) = ν_c(1) δ^{(c)}_K(1) / φ(c)`.

* `mellinW_wDual_one`: `w̃^♯(1) = 2 w̃(1)`, so the prefactors `(Qk/2) w̃^♯(1)` and `Qk w̃(1)` agree.
* `smallPart_main_eq`: the pair form of `S^{(0)}_{≤Y}`.
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid

/-- `w̃^♯(1) = 2 w̃(1)`. -/
theorem mellinW_wDual_one (w : YWeight) : mellinW (wDual w) 1 = 2 * mellinW w 1 := by
  unfold mellinW
  have hf : (fun u : ℝ ↦ (((wDual w).w u : ℝ) : ℂ)) =
      fun u : ℝ ↦ (u : ℂ) ^ (-2 : ℂ) • (fun t : ℝ ↦ ((w.w ((2 * t)⁻¹) : ℝ) : ℂ)) u := by
    funext u
    simp only [wDual_w, smul_eq_mul, one_div]
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, cpow_neg, cpow_natCast]
      push_cast
      field_simp
  rw [hf, mellin_cpow_smul]
  have h3 := mellin_comp_mul_left (fun s : ℝ ↦ ((w.w s⁻¹ : ℝ) : ℂ)) (1 + -2 : ℂ)
    (by norm_num : (0 : ℝ) < 2)
  have h4 := mellin_comp_inv (fun s : ℝ ↦ ((w.w s : ℝ) : ℂ)) (1 + -2 : ℂ)
  beta_reduce at h3 h4 ⊢
  rw [h3, h4]
  norm_num

/-- The common residue kernel `κ₀(c, K) = ν_c(1) δ^{(c)}_K(1) / φ(c)`. -/
noncomputable def kap0 (c K : ℕ) : ℂ := (c.totient : ℂ)⁻¹ * (nuFac c 1 * deltaFac c K 1)

open scoped Classical in
/-- The per-pair weight of `S^{(0)}_{≤Y}`. -/
noncomputable def aSmall (Q Y : ℝ) (k : ℕ) (u v : ℕ × ℕ) : ℂ :=
  ∑ x ∈ allPrim ⌊2 * Q⌋₊, ∑ r ∈ moduliW Q,
    if smallCond Y k r x u v then
      kap0 x.1 (k * (u.1 * u.2 * v.1 * v.2)) *
        ((x.2 u.1 * conj (x.2 u.2)) * conj (x.2 v.1 * conj (x.2 v.2)))
    else 0

/-- **`S^{(0)}_{≤Y}` as a pair sum.** -/
theorem smallPart_main_eq (w : YWeight) (Q T N Y : ℝ) (k : ℕ) (α : ℕ × ℕ → ℂ) :
    smallPart w Q T N Y k α (mainF w Q k) =
      ((Q * k : ℝ) : ℂ) * mellinW w 1 * eProd 1 *
        ∑ u ∈ pairs N, ∑ v ∈ pairs N, α u * conj (α v) * wHat w T (logRatio u v) *
          aSmall Q Y k u v := by
  classical
  unfold smallPart aSmall
  conv_lhs => enter [2, x]; rw [sum_comm]; enter [2, u]; rw [sum_comm]
  conv_lhs => rw [sum_comm]; enter [2, u]; rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ sum_congr rfl fun x hx ↦
    sum_congr rfl fun r hr ↦ ?_
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := one_le_of_mem_moduliW hr; omega)
  have hc0 : (x.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (mem_allPrim.1 hx).1.1; omega)
  split_ifs with h
  · unfold mainF kap0 charPart
    have e1 : ((Q / (r * x.1) : ℝ) : ℂ) = (Q : ℂ) * ((r : ℂ) * (x.1 : ℂ))⁻¹ := by
      push_cast; ring
    have e2 : (((r * k : ℕ)) : ℂ) = (r : ℂ) * (k : ℂ) := by push_cast; ring
    have e3 : ((Q * k : ℝ) : ℂ) = (Q : ℂ) * (k : ℂ) := by push_cast; ring
    rw [e1, e2, e3, map_mul]
    generalize (r : ℂ) = R at hr0 ⊢
    generalize (x.1 : ℂ) = C at hc0 ⊢
    generalize ((x.1.totient : ℕ) : ℂ) = P
    have key : R * C * (R * C)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero hr0 hc0)
    linear_combination (↑Q * ↑k * P⁻¹ * (α u * (x.2 u.1 * conj (x.2 u.2)) * (conj (α v) *
      conj (x.2 v.1 * conj (x.2 v.2)))) * (mellinW w 1 * (eProd 1 * nuFac x.1 1 *
      deltaFac x.1 (k * (u.1 * u.2 * v.1 * v.2)) 1)) * wHat w T (logRatio u v)) * key
  · simp

end Young.Hybrid
