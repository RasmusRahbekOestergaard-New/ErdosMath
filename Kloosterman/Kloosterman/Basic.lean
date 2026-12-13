/-
Kloosterman sums: definition and elementary properties.
-/
import Mathlib

/-!
# Kloosterman sums

For a modulus `q ≥ 1` and `a, b : ZMod q`, the Kloosterman sum is

`K(a, b; q) = ∑_{x ∈ (ℤ/q)ˣ} e((a x + b x⁻¹)/q)`, with `e(t) = exp(2πit)` (`kloosterman`).

This file proves the elementary properties, for every modulus:

* `kloosterman_comm`: `K(a, b) = K(b, a)`;
* `kloosterman_mul_unit`: `K(a u, b) = K(a, b u)` for a unit `u`, and hence
  `K(u, b) = K(1, b u)` (`kloosterman_unit_eq`);
* `conj_kloosterman`, `kloosterman_im`: `K(a, b)` is real;
* `norm_kloosterman_le`: the trivial bound `|K(a, b)| ≤ φ(q)`;
* `kloosterman_zero_zero`: `K(0, 0) = φ(q)`;
* `kloosterman_zero_right`: for a prime modulus and `a ≠ 0`, `K(a, 0) = −1`.
-/

open Finset

namespace Kloosterman

variable {q : ℕ} [NeZero q]

/-- `|e(x/q)| = 1`. -/
theorem norm_stdAddChar (x : ZMod q) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

/-- The conjugate of `e(x/q)` is `e(−x/q)`. -/
theorem conj_stdAddChar (x : ZMod q) :
    (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [← Complex.inv_eq_conj (norm_stdAddChar x), AddChar.map_neg_eq_inv]

/-- Orthogonality: `∑_{i mod q} e(i t/q)` is `q` if `t = 0` and `0` otherwise. -/
theorem sum_stdAddChar_mul (t : ZMod q) :
    ∑ i : ZMod q, ZMod.stdAddChar (i * t) = if t = 0 then (q : ℂ) else 0 := by
  simp_rw [mul_comm _ t]
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

/-- The Kloosterman sum `K(a, b; q) = ∑_{x ∈ (ℤ/q)ˣ} e((a x + b x⁻¹)/q)`. -/
noncomputable def kloosterman (a b : ZMod q) : ℂ :=
  ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (a * (x : ZMod q) + b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))

/-- `K(a, b) = K(b, a)`. -/
theorem kloosterman_comm (a b : ZMod q) : kloosterman a b = kloosterman b a := by
  unfold kloosterman
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun x ↦ ?_
  simp [add_comm]

/-- `K(a u, b) = K(a, b u)` for a unit `u`. -/
theorem kloosterman_mul_unit (a b : ZMod q) (u : (ZMod q)ˣ) :
    kloosterman (a * (u : ZMod q)) b = kloosterman a (b * (u : ZMod q)) := by
  unfold kloosterman
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun x ↦ ?_
  have h : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := u.mul_inv
  congr 1
  simp only [Equiv.coe_mulLeft, Units.val_mul, mul_inv_rev]
  linear_combination (-(b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))) * h

/-- `K(u, b) = K(1, b u)` for a unit `u`. -/
theorem kloosterman_unit_eq (b : ZMod q) (u : (ZMod q)ˣ) :
    kloosterman (u : ZMod q) b = kloosterman 1 (b * (u : ZMod q)) := by
  simpa using kloosterman_mul_unit 1 b u

/-- `K(a u, b u⁻¹) = K(a, b)` for a unit `u`. -/
theorem kloosterman_mul_unit_inv (a b : ZMod q) (u : (ZMod q)ˣ) :
    kloosterman (a * (u : ZMod q)) (b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) = kloosterman a b := by
  rw [kloosterman_mul_unit, mul_assoc, Units.inv_mul, mul_one]

/-- Kloosterman sums are real: `K(a, b)` equals its complex conjugate. -/
theorem conj_kloosterman (a b : ZMod q) :
    (starRingEnd ℂ) (kloosterman a b) = kloosterman a b := by
  unfold kloosterman
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x ↦ ?_
  rw [conj_stdAddChar]
  congr 1
  simp only [Equiv.neg_apply, Units.val_neg, inv_neg]
  ring

/-- Kloosterman sums are real: the imaginary part vanishes. -/
theorem kloosterman_im (a b : ZMod q) : (kloosterman a b).im = 0 :=
  Complex.conj_eq_iff_im.1 (conj_kloosterman a b)

/-- The trivial bound `|K(a, b; q)| ≤ φ(q)`. -/
theorem norm_kloosterman_le (a b : ZMod q) : ‖kloosterman a b‖ ≤ q.totient := by
  unfold kloosterman
  refine (norm_sum_le _ _).trans ?_
  simp [ZMod.card_units_eq_totient]

/-- `K(0, 0; q) = φ(q)`. -/
theorem kloosterman_zero_zero : kloosterman (0 : ZMod q) 0 = q.totient := by
  simp [kloosterman, ZMod.card_units_eq_totient]

/-- For a prime modulus and `a ≠ 0`, `K(a, 0; p) = −1` (a Ramanujan sum). -/
theorem kloosterman_zero_right {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    kloosterman a 0 = -1 := by
  have h := sum_stdAddChar_mul (q := p) a
  rw [if_neg ha] at h
  have hs : ∑ x : (ZMod p)ˣ, ZMod.stdAddChar (a * (x : ZMod p)) =
      ∑ i : ZMod p, if i = 0 then (0 : ℂ) else ZMod.stdAddChar (a * i) := by
    refine Fintype.sum_of_injective (fun x : (ZMod p)ˣ ↦ (x : ZMod p)) Units.val_injective _ _
      (fun i hi ↦ ?_) fun x ↦ ?_
    · have : i = 0 := by
        by_contra h0
        exact hi ⟨Units.mk0 i h0, rfl⟩
      simp [this]
    · simp
  have h1 : ∑ i : ZMod p, (if i = 0 then (0 : ℂ) else ZMod.stdAddChar (a * i)) =
      ∑ i : ZMod p, ZMod.stdAddChar (i * a) - 1 := by
    have : ∀ i : ZMod p, (if i = 0 then (0 : ℂ) else ZMod.stdAddChar (a * i)) =
        ZMod.stdAddChar (i * a) - if i = 0 then 1 else 0 := by
      intro i
      split_ifs with hi
      · simp [hi]
      · simp [mul_comm]
    simp_rw [this, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
  simp only [kloosterman, zero_mul, add_zero]
  rw [hs, h1, h, zero_sub]

end Kloosterman
