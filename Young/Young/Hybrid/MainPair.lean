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


section inf
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

open scoped Classical in
/-- `rMain` with the prefactor `Q k w̃(1) P(1)` removed. -/
noncomputable def rMain0 (Q : ℝ) (k g d B J m₁ m₂ : ℕ) : ℂ :=
  ∑ j ∈ range (J + 2), ∑ r₀ ∈ Icc 1 B, ∑ x ∈ allPrim B,
    if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ Nat.Coprime x.1 (k * g * (m₁ * m₂)) ∧
        ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
      indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) *
        (omega0 (2 * ((m₁ - m₂ : ℕ) : ℝ) / 2 ^ j) : ℂ) * kap0 x.1 (k * g * (m₁ * m₂))
    else 0

theorem rMain_eq (w : YWeight) (Q : ℝ) (k g d B J m₁ m₂ : ℕ) :
    rMain w Q k g d B J m₁ m₂ = ((Q * k : ℝ) : ℂ) * mellinW w 1 * eProd 1 *
      rMain0 Q k g d B J m₁ m₂ := by
  classical
  unfold rMain rMain0
  simp only [mul_sum]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun r₀ _ ↦ sum_congr rfl fun x _ ↦ ?_
  split_ifs
  · unfold kap0
    rw [mellinW_wDual_one]
    push_cast
    ring
  · simp

/-- The per-pair weight of the residue part of `O₊`, at the true gcds. -/
noncomputable def aInf (Q : ℝ) (k B J : ℕ) (x y : ℕ × ℕ) : ℂ :=
  ∑ d ∈ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2).divisors, (μ d : ℂ) *
    rMain0 Q k (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) d B J
      (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)

theorem logRatio_eq_mOne_mTwo {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    Real.log (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) -
      Real.log (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) = logRatio x y := by
  obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
  obtain ⟨h1, h2⟩ := cross_div_eq hx hy
  have hg : 0 < crossGcd x y := by rw [crossGcd_eq hx hy]; positivity
  have hd1 : crossGcd x y ∣ x.1 * y.2 := by
    rw [crossGcd_eq hx hy]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hd2 : crossGcd x y ∣ y.1 * x.2 := by
    rw [crossGcd_eq hx hy]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  rw [← h1, ← h2, Nat.cast_div hd1 (by positivity), Nat.cast_div hd2 (by positivity)]
  unfold logRatio
  have p1 : (0 : ℝ) < ((x.1 * y.2 : ℕ) : ℝ) := by positivity
  have p2 : (0 : ℝ) < ((y.1 * x.2 : ℕ) : ℝ) := by positivity
  rw [Real.log_div p1.ne' (by positivity), Real.log_div p2.ne' (by positivity)]
  ring

/-- **The residue part of `O₊` as a pair sum** (at the true gcds). -/
theorem mainInf_eq (w : YWeight) (Q T N : ℝ) (k B J : ℕ) (α : ℕ × ℕ → ℂ) :
    (∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
        (μ e₁ : ℂ) * (μ e₂ : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then
            mainInfF w Q T k B J α g₁ g₂ x y else 0) =
      ((Q * k : ℝ) : ℂ) * mellinW w 1 * eProd 1 *
        ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y <
              mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y then
            α x * conj (α y) * wHat w T (logRatio x y) * aInf Q k B J x y
          else 0 := by
  rw [← sum_pairs_gcd_eq N (fun g₁ g₂ x y ↦ mainInfF w Q T k B J α g₁ g₂ x y), mul_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun y hy ↦ ?_
  simp only [mainInfF]
  split_ifs with h
  · rw [logRatio_eq_mOne_mTwo hx hy, aInf]
    simp only [mul_sum]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [rMain_eq]
    ring
  · simp

end inf


theorem div_lt_div_iff_of_dvd' {a b c : ℕ} (hc : 0 < c) (ha : c ∣ a) (hb : c ∣ b) :
    a / c < b / c ↔ a < b := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  rw [Nat.mul_div_cancel_left _ hc, Nat.mul_div_cancel_left _ hc]
  exact (Nat.mul_lt_mul_left hc).symm

theorem mTwo_lt_mOne_iff {N : ℝ} {x y : ℕ × ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y < mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y ↔
      y.1 * x.2 < x.1 * y.2 := by
  obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
  obtain ⟨h1, h2⟩ := cross_div_eq hx hy
  have hg : 0 < crossGcd x y := by rw [crossGcd_eq hx hy]; positivity
  have hd1 : crossGcd x y ∣ x.1 * y.2 := by
    rw [crossGcd_eq hx hy]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hd2 : crossGcd x y ∣ y.1 * x.2 := by
    rw [crossGcd_eq hx hy]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  rw [← h1, ← h2]
  exact div_lt_div_iff_of_dvd' hg hd2 hd1

theorem mellinW_one_eq (w : YWeight) :
    mellinW w 1 = ((∫ t in Set.Ioi (0 : ℝ), w.w t : ℝ) : ℂ) := by
  unfold mellinW mellin
  rw [← integral_complex_ofReal]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  simp

theorem conj_eFac_one (p : ℕ) : conj (eFac p 1) = eFac p 1 := by
  unfold eFac
  rw [show (-(1 : ℂ)) = ((-1 : ℝ) : ℂ) by push_cast; ring,
    show ((p : ℂ)) = (((p : ℝ)) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow (Nat.cast_nonneg p)]
  simp only [map_add, map_one, map_div₀, map_sub, Complex.conj_ofReal]

theorem conj_kap0 (c K : ℕ) : conj (kap0 c K) = kap0 c K := by
  unfold kap0 nuFac deltaFac
  simp only [map_mul, map_inv₀, map_natCast, map_prod, conj_eFac_one, map_sub, map_one]
  congr 2
  refine prod_congr rfl fun p _ ↦ ?_
  congr 1
  rw [show (-(1 : ℂ)) = ((-1 : ℝ) : ℂ) by push_cast; ring,
    show ((p : ℂ)) = (((p : ℝ)) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow (Nat.cast_nonneg p),
    Complex.conj_ofReal]

theorem conj_mainConst (w : YWeight) (Q : ℝ) (k : ℕ) :
    conj (((Q * k : ℝ) : ℂ) * mellinW w 1 * eProd 1) = ((Q * k : ℝ) : ℂ) * mellinW w 1 * eProd 1 := by
  rw [map_mul, map_mul, Complex.conj_ofReal, mellinW_one_eq, Complex.conj_ofReal, eProd_one,
    map_div₀, map_mul, ← riemannZeta_conj, ← riemannZeta_conj, ← riemannZeta_conj]
  simp only [map_ofNat]

theorem smallCond_comm {Y : ℝ} {k r : ℕ} {x : Σ j : ℕ, DirichletCharacter ℂ j} {u v : ℕ × ℕ}
    (h : smallCond Y k r x u v) : smallCond Y k r x v u := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  refine ⟨h1, ⟨?_, h3.symm⟩, ?_, h5⟩
  · rw [← ZMod.isUnit_iff_coprime] at h2 ⊢
    rw [show ((v.1 * u.2 : ℕ) : ZMod (r * k)) = ((u.1 * v.2 : ℕ) : ZMod (r * k)) from h3.symm] at h2
    simpa [mul_comm] using h2
  · have : k * (v.1 * v.2 * u.1 * u.2) = k * (u.1 * u.2 * v.1 * v.2) := by ring
    rw [this]; exact h4

open scoped Classical in
theorem aSmall_swap (Q Y : ℝ) (k : ℕ) (u v : ℕ × ℕ) :
    aSmall Q Y k v u = conj (aSmall Q Y k u v) := by
  unfold aSmall
  rw [map_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  have hiff : smallCond Y k r x v u ↔ smallCond Y k r x u v := ⟨smallCond_comm, smallCond_comm⟩
  by_cases h : smallCond Y k r x u v
  · rw [if_pos (hiff.2 h), if_pos h]
    simp only [map_mul, conj_kap0, Complex.conj_conj]
    have : k * (v.1 * v.2 * u.1 * u.2) = k * (u.1 * u.2 * v.1 * v.2) := by ring
    rw [this]; ring
  · rw [if_neg (fun h' ↦ h (hiff.1 h')), if_neg h, map_zero]

theorem termS_swap (w : YWeight) (Q T Y : ℝ) (k : ℕ) (α : ℕ × ℕ → ℂ) (x y : ℕ × ℕ) :
    α y * conj (α x) * wHat w T (logRatio y x) * aSmall Q Y k y x =
      conj (α x * conj (α y) * wHat w T (logRatio x y) * aSmall Q Y k x y) := by
  rw [logRatio_comm, wHat_neg, aSmall_swap]
  simp only [map_mul, Complex.conj_conj]
  ring

/-- The off-diagonal difference `Σ_{y₁x₂ < x₁y₂} ααW (a_small − a_∞)`. -/
noncomputable def offD (w : YWeight) (Q T N Y : ℝ) (k B J : ℕ) (α : ℕ × ℕ → ℂ) : ℂ :=
  ∑ x ∈ pairs N, ∑ y ∈ pairs N,
    if y.1 * x.2 < x.1 * y.2 then
      α x * conj (α y) * wHat w T (logRatio x y) * (aSmall Q Y k x y - aInf Q k B J x y)
    else 0

theorem main_diff_sum_eq (w : YWeight) (Q T N Y : ℝ) (k B J : ℕ) (α : ℕ × ℕ → ℂ) :
    let Minf := ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y <
              mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y then
            α x * conj (α y) * wHat w T (logRatio x y) * aInf Q k B J x y
          else 0
    (∑ u ∈ pairs N, ∑ v ∈ pairs N, α u * conj (α v) * wHat w T (logRatio u v) *
          aSmall Q Y k u v) - (Minf + conj Minf) =
      (∑ x ∈ pairs N, α x * conj (α x) * wHat w T (logRatio x x) * aSmall Q Y k x x) +
        (offD w Q T N Y k B J α + conj (offD w Q T N Y k B J α)) := by
  intro Minf
  set tS : ℕ × ℕ → ℕ × ℕ → ℂ := fun x y ↦
    α x * conj (α y) * wHat w T (logRatio x y) * aSmall Q Y k x y with htS
  have hM : Minf = ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      if y.1 * x.2 < x.1 * y.2 then
        α x * conj (α y) * wHat w T (logRatio x y) * aInf Q k B J x y else 0 := by
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    rw [if_congr (mTwo_lt_mOne_iff hx hy) rfl rfl]
  have split : ∀ x y : ℕ × ℕ, tS x y =
      (if x.1 * y.2 = y.1 * x.2 then tS x y else 0) +
      (if y.1 * x.2 < x.1 * y.2 then tS x y else 0) +
      (if x.1 * y.2 < y.1 * x.2 then tS x y else 0) := by
    intro x y
    rcases lt_trichotomy (x.1 * y.2) (y.1 * x.2) with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have hdiag : ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      (if x.1 * y.2 = y.1 * x.2 then tS x y else 0) = ∑ x ∈ pairs N, tS x x := by
    refine sum_congr rfl fun x hx ↦ ?_
    rw [sum_eq_single x]
    · rw [if_pos rfl]
    · intro y hy hyx
      rw [if_neg]
      intro h
      exact hyx (eq_of_mul_eq (coprime_of_mem_pairs hx) (coprime_of_mem_pairs hy) h).symm
    · intro hx'; exact absurd hx hx'
  have hneg : ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      (if x.1 * y.2 < y.1 * x.2 then tS x y else 0) =
      conj (∑ x ∈ pairs N, ∑ y ∈ pairs N, if y.1 * x.2 < x.1 * y.2 then tS x y else 0) := by
    rw [sum_comm, map_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [map_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    have := termS_swap w Q T Y k α y x
    split_ifs <;> simp [htS, this]
  have hoff : (∑ x ∈ pairs N, ∑ y ∈ pairs N, if y.1 * x.2 < x.1 * y.2 then tS x y else 0) -
      Minf = offD w Q T N Y k B J α := by
    rw [hM, ← sum_sub_distrib]
    unfold offD
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    split_ifs
    · simp only [htS]; ring
    · simp
  rw [show (∑ u ∈ pairs N, ∑ v ∈ pairs N, α u * conj (α v) * wHat w T (logRatio u v) *
      aSmall Q Y k u v) = ∑ x ∈ pairs N, ∑ y ∈ pairs N, tS x y from rfl]
  rw [show ∑ x ∈ pairs N, ∑ y ∈ pairs N, tS x y = _ from
    sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ split x y]
  simp only [sum_add_distrib]
  rw [hdiag, hneg, ← hoff, map_sub]
  ring

end Young.Hybrid
