/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# Detecting primitivity (Theorem 1.5, stage C: Lemma 4.5)

For `q ≥ 1` there are coefficients `c(u)`, `u ∈ (ℤ/q)ˣ`, with `Σ_u |c(u)| ≤ τ(q)` and
`Σ_u c(u) ψ(u) = 1[ψ primitive]` for every Dirichlet character `ψ` mod `q`.

The paper's formula (4.13) sums `ψ(1 + (q/d) y)` over all `y mod d`, which is off by the
non-units among `1 + (q/d) y` (for instance `q = 2`, `ψ` trivial). We use the units version: let
`K_m = {u ∈ (ℤ/q)ˣ : u ≡ 1 (mod m)}` for `m ∣ q`. Then `|K_m|⁻¹ Σ_{u ∈ K_m} ψ(u) = 1[cond ψ ∣ m]`
(orthogonality on the subgroup `K_m`), and Möbius inversion over `d ∣ q` with `m = q/d` gives
`Σ_{d ∣ q} μ(d) 1[cond ψ ∣ q/d] = 1[cond ψ = q]`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Young.Hybrid

private theorem sum_moebius_divisors_eq' (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℂ) = if n = 1 then 1 else 0 := by
  have := congrArg (fun f : ArithmeticFunction ℂ ↦ f n) (coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at this
  rw [← this, Nat.sum_divisorsAntidiagonal (fun a b ↦ ((μ : ArithmeticFunction ℂ) a) *
    ((ζ : ArithmeticFunction ℂ) b))]
  refine sum_congr rfl fun d hd ↦ ?_
  have h0 : n / d ≠ 0 := by
    have := Nat.mem_divisors.1 hd
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero this.2) this.1)
      (Nat.pos_of_mem_divisors hd)).ne'
  simp [h0]

variable {q : ℕ} [NeZero q]

/-- `K_m = {u ∈ (ℤ/q)ˣ : u ≡ 1 (mod m)}`. -/
noncomputable def kerSet (q : ℕ) [NeZero q] (m : ℕ) : Finset (ZMod q)ˣ :=
  univ.filter fun u ↦ ((u : ZMod q).cast : ZMod m) = 1

theorem mem_kerSet_iff {m : ℕ} (hm : m ∣ q) (u : (ZMod q)ˣ) :
    u ∈ kerSet q m ↔ u ∈ (ZMod.unitsMap hm).ker := by
  rw [kerSet, mem_filter, MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_def]
  simp [ZMod.castHom_apply]

theorem one_mem_kerSet {m : ℕ} (hm : m ∣ q) : (1 : (ZMod q)ˣ) ∈ kerSet q m :=
  (mem_kerSet_iff hm 1).2 (one_mem _)

theorem card_kerSet_pos {m : ℕ} (hm : m ∣ q) : 0 < (kerSet q m).card :=
  card_pos.2 ⟨1, one_mem_kerSet hm⟩

/-- **Orthogonality on `K_m`**: `Σ_{u ∈ K_m} ψ(u) = |K_m| · 1[cond ψ ∣ m]`. -/
theorem sum_kerSet_char (ψ : DirichletCharacter ℂ q) {m : ℕ} (hm : m ∣ q) :
    ∑ u ∈ kerSet q m, ψ u = if ψ.conductor ∣ m then ((kerSet q m).card : ℂ) else 0 := by
  have hiff : ψ.conductor ∣ m ↔ (ZMod.unitsMap hm).ker ≤ ψ.toUnitHom.ker := by
    rw [← DirichletCharacter.mem_conductorSet_iff_conductor_dvd ψ hm,
      DirichletCharacter.mem_conductorSet_iff, DirichletCharacter.factorsThrough_iff_ker_unitsMap hm]
  split_ifs with h
  · rw [hiff] at h
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun u hu ↦ ?_
    have := h ((mem_kerSet_iff hm u).1 hu)
    rw [MonoidHom.mem_ker] at this
    rw [← MulChar.coe_toUnitHom, this]
    simp
  · rw [hiff] at h
    set K := (ZMod.unitsMap hm).ker
    let f : K →* ℂ := (Units.coeHom ℂ).comp (ψ.toUnitHom.comp K.subtype)
    have hf : f ≠ 1 := by
      intro hf1
      apply h
      intro x hx
      have := DFunLike.congr_fun hf1 ⟨x, hx⟩
      simp only [f, MonoidHom.comp_apply, Subgroup.coe_subtype, Units.coeHom_apply,
        MonoidHom.one_apply] at this
      rw [MonoidHom.mem_ker]
      exact Units.ext this
    have h0 := sum_hom_units_eq_zero f hf
    rw [← h0]
    rw [Finset.sum_subtype (kerSet q m) (p := fun u ↦ u ∈ K) (fun u ↦ mem_kerSet_iff hm u)]
    refine sum_congr rfl fun u _ ↦ ?_
    simp [f]

/-- The detecting coefficients `c(u) = Σ_{d ∣ q} μ(d) |K_{q/d}|⁻¹ 1[u ∈ K_{q/d}]`. -/
noncomputable def cPrim (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) : ℂ :=
  ∑ d ∈ q.divisors, (μ d : ℂ) / ((kerSet q (q / d)).card : ℂ) *
    if u ∈ kerSet q (q / d) then 1 else 0

open scoped Classical in
/-- **Lemma 4.5, detection**: `Σ_u c(u) ψ(u) = 1[ψ primitive]`. -/
theorem sum_cPrim_mul (ψ : DirichletCharacter ℂ q) :
    ∑ u : (ZMod q)ˣ, cPrim q u * ψ u = if ψ.IsPrimitive then 1 else 0 := by
  have hq : q ≠ 0 := NeZero.ne q
  simp only [cPrim, sum_mul]
  rw [sum_comm]
  have step : ∀ d ∈ q.divisors, ∑ u : (ZMod q)ˣ, (μ d : ℂ) / ((kerSet q (q / d)).card : ℂ) *
      (if u ∈ kerSet q (q / d) then 1 else 0) * ψ u =
      (μ d : ℂ) * if ψ.conductor ∣ q / d then 1 else 0 := by
    intro d hd
    have hdq : q / d ∣ q := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)
    have hc : ((kerSet q (q / d)).card : ℂ) ≠ 0 := by exact_mod_cast (card_kerSet_pos hdq).ne'
    simp_rw [mul_assoc, ite_mul, one_mul, zero_mul, ← mul_sum]
    rw [← sum_filter, show univ.filter (· ∈ kerSet q (q / d)) = kerSet q (q / d) by ext; simp,
      sum_kerSet_char ψ hdq]
    split_ifs
    · field_simp
    · simp
  rw [sum_congr rfl step]
  -- Möbius: `Σ_{d ∣ q} μ(d) 1[c ∣ q/d] = Σ_{d ∣ q/c} μ(d)`.
  set c := ψ.conductor
  have hcq : c ∣ q := ψ.conductor_dvd_level
  have hc0 : c ≠ 0 := ψ.conductor_ne_zero
  obtain ⟨e, he⟩ := hcq
  have he0 : e ≠ 0 := by rintro rfl; simp at he; exact hq he
  have key : ∀ d ∈ q.divisors, (c ∣ q / d ↔ d ∣ e) := by
    intro d hd
    have hd' := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨f, ?_⟩
      have : q = d * (c * f) := by rw [← hf, Nat.mul_div_cancel' hd']
      rw [he] at this
      have : c * e = c * (d * f) := by rw [this]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hc0) this
    · rintro ⟨f, rfl⟩
      refine ⟨f, ?_⟩
      rw [he, show c * (d * f) = d * (c * f) by ring, Nat.mul_div_cancel_left _ hd0]
  have hsub : e.divisors ⊆ q.divisors := Nat.divisors_subset_of_dvd hq ⟨c, by rw [he]; ring⟩
  rw [show ∑ d ∈ q.divisors, (μ d : ℂ) * (if c ∣ q / d then 1 else 0) =
      ∑ d ∈ e.divisors, (μ d : ℂ) by
    rw [← sum_subset hsub (fun d hd hde ↦ ?_)]
    · refine sum_congr rfl fun d hd ↦ ?_
      rw [if_pos ((key d (hsub hd)).2 (Nat.dvd_of_mem_divisors hd)), mul_one]
    · rw [if_neg (fun h ↦ hde (Nat.mem_divisors.2 ⟨(key d hd).1 h, he0⟩)), mul_zero],
    sum_moebius_divisors_eq']
  have : ψ.IsPrimitive ↔ e = 1 := by
    rw [DirichletCharacter.isPrimitive_def]
    show c = q ↔ e = 1
    constructor
    · intro h
      have : c * e = c * 1 := by rw [← he, mul_one]; exact h.symm
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hc0) this
    · rintro rfl; rw [he, mul_one]
  simp only [this]

/-- **Lemma 4.5, size**: `Σ_u |c(u)| ≤ τ(q)`. -/
theorem sum_norm_cPrim_le (q : ℕ) [NeZero q] :
    ∑ u : (ZMod q)ˣ, ‖cPrim q u‖ ≤ (q.divisors.card : ℝ) := by
  calc ∑ u : (ZMod q)ˣ, ‖cPrim q u‖
      ≤ ∑ u : (ZMod q)ˣ, ∑ d ∈ q.divisors, ‖(μ d : ℂ) / ((kerSet q (q / d)).card : ℂ) *
          if u ∈ kerSet q (q / d) then 1 else 0‖ := sum_le_sum fun u _ ↦ norm_sum_le _ _
    _ = ∑ d ∈ q.divisors, ∑ u : (ZMod q)ˣ, ‖(μ d : ℂ) / ((kerSet q (q / d)).card : ℂ) *
          if u ∈ kerSet q (q / d) then 1 else 0‖ := sum_comm
    _ ≤ ∑ d ∈ q.divisors, (1 : ℝ) := by
        refine sum_le_sum fun d hd ↦ ?_
        have hc : (0 : ℝ) < (kerSet q (q / d)).card := by
          exact_mod_cast card_kerSet_pos (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
        have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
        calc ∑ u : (ZMod q)ˣ, ‖(μ d : ℂ) / ((kerSet q (q / d)).card : ℂ) *
              if u ∈ kerSet q (q / d) then 1 else 0‖
            = ∑ u ∈ kerSet q (q / d), ‖(μ d : ℂ)‖ / ((kerSet q (q / d)).card : ℝ) := by
              rw [← sum_filter_add_sum_filter_not univ (· ∈ kerSet q (q / d))]
              rw [show univ.filter (· ∈ kerSet q (q / d)) = kerSet q (q / d) by ext; simp]
              rw [sum_eq_zero (s := univ.filter _) fun u hu ↦ by
                rw [mem_filter] at hu; simp [hu.2], add_zero]
              refine sum_congr rfl fun u hu ↦ ?_
              rw [if_pos hu, mul_one, norm_div, Complex.norm_natCast]
          _ = ‖(μ d : ℂ)‖ := by
              rw [sum_const, nsmul_eq_mul]; field_simp
          _ ≤ 1 := hμ
    _ = q.divisors.card := by simp

end Young.Hybrid
