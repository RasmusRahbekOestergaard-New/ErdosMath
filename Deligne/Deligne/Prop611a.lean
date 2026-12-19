module

public import Deligne.Polymath8aSection6
public import Deligne.KloostermanWeil

/-!
# Polymath8a Proposition 6.11, (6.11), for `m = 3`, from Weil's bound

The first estimate of Polymath8a's Proposition 6.11 does not need Deligne when `m = 3`.
Substituting `x = u v w`,

  ∑_{x ≠ 0} Kl₃(x) e(bx/p) = p⁻¹ ∑_{u, v, w ≠ 0} e((u + v + w + b u v w)/p)
                          = p⁻¹ (p · K(-b⁻¹, 1; p) - 1)   (b ≠ 0),

and the sum is `-p⁻¹` for `b = 0`. Weil's bound `|K| ≤ 2√p` gives the bound `3√p`.
So `Polymath8aProp611a` holds with `C = 3`, with no hypothesis.
-/

@[expose] public section

namespace Deligne

open ZMod KloostermanWeil

variable {p : ℕ} [hp : Fact p.Prime]

lemma sum_units_eq_sum_sub (f : ZMod p → ℂ) :
    ∑ x : (ZMod p)ˣ, f (x : ZMod p) = ∑ x, f x - f 0 := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
  congr 1
  rw [Finset.sum_subtype (Finset.univ.erase (0 : ZMod p)) (p := fun x => x ≠ 0) (by simp)]
  exact Fintype.sum_equiv unitsEquivNeZero _ _ (fun x => rfl)

lemma sum_units_stdAddChar_mul (t : ZMod p) :
    ∑ w : (ZMod p)ˣ, stdAddChar ((w : ZMod p) * t) = (if t = 0 then (p : ℂ) else 0) - 1 := by
  rw [sum_units_eq_sum_sub (fun w => stdAddChar (w * t)),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  simp

lemma sum_units_stdAddChar : ∑ u : (ZMod p)ˣ, stdAddChar (u : ZMod p) = -1 := by
  simpa using sum_units_stdAddChar_mul (p := p) 1

/-- The substitution `x = u v w`. -/
lemma sum_hyperKloosterman3_mul (b : ZMod p) :
    ∑ x : (ZMod p)ˣ, hyperKloosterman3 p x * stdAddChar (b * (x : ZMod p)) =
      ∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ, stdAddChar ((u : ZMod p) + (v : ZMod p)) *
        ((if 1 + b * u * v = 0 then (p : ℂ) else 0) - 1) := by
  unfold hyperKloosterman3
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← sum_units_stdAddChar_mul, Finset.mul_sum]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft (u * v))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  have h2 : ((u * v * w : (ZMod p)ˣ) : ZMod p) * (((u * v)⁻¹ : (ZMod p)ˣ) : ZMod p) = w := by
    rw [← Units.val_mul, mul_comm (u * v) w, mul_inv_cancel_right]
  simp only [Equiv.coe_mulLeft]
  rw [h2]
  push_cast
  ring

/-- The sum over the curve `1 + b u v = 0` is a Kloosterman sum. -/
lemma norm_sum_curve_le (b : ZMod p) :
    ‖∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
        if 1 + b * u * v = 0 then stdAddChar ((u : ZMod p) + (v : ZMod p)) else 0‖ ≤ 2 * Real.sqrt p := by
  by_cases hb : b = 0
  · simp [hb]
  have hinner : ∀ u : (ZMod p)ˣ, (∑ v : (ZMod p)ˣ,
      if 1 + b * u * v = 0 then stdAddChar ((u : ZMod p) + (v : ZMod p)) else 0) =
      stdAddChar (1 * (u : ZMod p) + (-b⁻¹) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
    intro u
    have hu : (u : ZMod p) ≠ 0 := u.ne_zero
    rw [sum_units_eq_sum_sub (fun y : ZMod p => if 1 + b * (u : ZMod p) * y = 0 then
      stdAddChar ((u : ZMod p) + y) else 0)]
    have hiff : ∀ y : ZMod p, (1 + b * u * y = 0) ↔ y = -(b * u)⁻¹ := by
      intro y
      constructor
      · intro h
        field_simp
        linear_combination h
      · rintro rfl
        field_simp
        ring
    simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h0 : (0 : ZMod p) ≠ -(b * u)⁻¹ := by
      exact (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hb hu))).symm
    rw [ite_eq_right_of_eq_false _ _ (eq_false h0), sub_zero, ← ZMod.inv_coe_unit]
    congr 1
    field_simp
  simp_rw [hinner]
  have := kloostermanUnitSum_prime_le_two_sqrt_of_not_both_zero prime_bound p (-b⁻¹) 1
    (Or.inr one_ne_zero)
  exact this

/-- **Polymath8a, Proposition 6.11, (6.11)** for `m = 3`, proved with `C = 3`. -/
theorem polymath8aProp611a : Polymath8aProp611a := by
  refine ⟨3, fun p _ b => ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt p := Real.one_le_sqrt.mpr hp1
  have hpos : (0 : ℝ) < p := by linarith
  unfold normKl3
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [sum_hyperKloosterman3_mul]
  have hsplit : (∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ, stdAddChar ((u : ZMod p) + (v : ZMod p)) *
        ((if 1 + b * u * v = 0 then (p : ℂ) else 0) - 1)) =
      (p : ℂ) * (∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
        if 1 + b * u * v = 0 then stdAddChar ((u : ZMod p) + (v : ZMod p)) else 0) - 1 := by
    have hone : (∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ, stdAddChar ((u : ZMod p) + (v : ZMod p))) = 1 := by
      simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
        sum_units_stdAddChar]
      norm_num
    calc _ = ∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
          ((p : ℂ) * (if 1 + b * u * v = 0 then stdAddChar ((u : ZMod p) + (v : ZMod p)) else 0)
            - stdAddChar ((u : ZMod p) + (v : ZMod p))) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> ring
      _ = _ := by
          simp only [Finset.sum_sub_distrib, Finset.mul_sum]
          rw [hone]
  rw [hsplit, norm_mul, norm_inv, Complex.norm_natCast]
  have hcurve := norm_sum_curve_le (p := p) b
  calc (p : ℝ)⁻¹ * ‖(p : ℂ) * _ - 1‖
      ≤ (p : ℝ)⁻¹ * ((p : ℝ) * (2 * Real.sqrt p) + 1) := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_natCast, norm_one]
        gcongr
    _ = 2 * Real.sqrt p + (p : ℝ)⁻¹ := by field_simp
    _ ≤ 3 * Real.sqrt p := by
        have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
        linarith

end Deligne
