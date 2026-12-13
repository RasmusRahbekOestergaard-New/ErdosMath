/-
Reduction of the Bombieri–Vinogradov sum to primitive characters.
-/
import ElliottHalberstam.Conductor
import ElliottHalberstam.PrimitiveReduction
import ElliottHalberstam.PrimePowers

/-!
# Reduction to primitive characters

`∑_{q ≤ Q} E_ψ(x; q) ≤ (∑_{k ≤ Q} 1/φ(k)) ∑_{2 ≤ d ≤ Q} (1/φ(d)) ∑*_{χ mod d} |ψ(x, χ)| + Q² log x`

(`sum_EPsi_le_primitive`): the sum of the error terms over the moduli is controlled by the
character sums `ψ(x, χ)` over primitive characters only.
-/

open Finset ArithmeticFunction

namespace ElliottHalberstam

/-- `|ψ(x, χ₀) − ψ(x)| ≤ ∑_{n ≤ x, (n, q) > 1} Λ(n)` for the principal character `χ₀` mod `q`. -/
theorem norm_psiChar_one_sub_le (q : ℕ) (x : ℝ) :
    ‖psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)‖ ≤
      ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n := by
  rw [psiChar, Chebyshev.psi, Complex.ofReal_sum, ← sum_sub_distrib, sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
  by_cases hn : Nat.Coprime n q
  · have h1 : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).2 hn)
    simp [hn, h1]
  · have h0 : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 0 :=
      MulChar.map_nonunit _ fun hu ↦ hn ((ZMod.isUnit_iff_coprime n q).1 hu)
    rw [if_pos hn, h0, mul_zero, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg vonMangoldt_nonneg]

open scoped Classical in
/-- One modulus: `E_ψ(x; q) ≤ (1/φ(q)) ∑_{χ ≠ χ₀} |ψ(x, χ*)| + q log x`. -/
theorem EPsi_le_primitive {q : ℕ} [NeZero q] (x : ℝ) :
    EPsi x q ≤ ((q.totient : ℝ))⁻¹ *
        ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ.primitiveCharacter‖ +
      q * Real.log (⌊x⌋₊ : ℝ) := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  set T : ℝ := ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n with hT
  have hTle : T ≤ q * Real.log (⌊x⌋₊ : ℝ) := sum_vonMangoldt_not_coprime_le (NeZero.ne q) _
  have hcard : (((univ.erase (1 : DirichletCharacter ℂ q)).card : ℕ) : ℝ) + 1 = q.totient := by
    have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [Nat.card_eq_fintype_card] at h
    rw [card_erase_of_mem (mem_univ _), card_univ, h]
    have : 1 ≤ q.totient := Nat.totient_pos.2 (NeZero.pos q)
    push_cast [Nat.cast_sub this]
    ring
  have h1 := totient_mul_EPsi_le (q := q) x
  have h2 : ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ‖ ≤
      ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), (‖psiChar x χ.primitiveCharacter‖ + T) := by
    refine sum_le_sum fun χ _ ↦ ?_
    have h := norm_psiChar_sub_primitive_le χ x
    have h' := norm_sub_norm_le (psiChar x χ) (psiChar x χ.primitiveCharacter)
    linarith
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h2
  have h3 := norm_psiChar_one_sub_le q x
  have h4 : (q.totient : ℝ) * EPsi x q ≤
      ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ.primitiveCharacter‖ +
        q.totient * T := by
    have e : (q.totient : ℝ) * T =
        ((univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * T + T := by rw [← hcard]; ring
    linarith
  have h5 : EPsi x q ≤ ((q.totient : ℝ))⁻¹ *
      (∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ.primitiveCharacter‖ +
        q.totient * T) := by
    rw [inv_mul_eq_div, le_div_iff₀ hφ, mul_comm]; exact h4
  rw [mul_add, inv_mul_cancel_left₀ hφ.ne'] at h5
  linarith

open scoped Classical in
/-- **Reduction to primitive characters.** -/
theorem sum_EPsi_le_primitive (x : ℝ) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, EPsi x q ≤
      (∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹) *
        ∑ d ∈ Icc 2 Q, ((d.totient : ℝ))⁻¹ *
          ∑ χ : DirichletCharacter ℂ d with χ.IsPrimitive, ‖psiChar x χ‖ +
      (Q : ℝ) ^ 2 * Real.log (⌊x⌋₊ : ℝ) := by
  set G : CharPair → ℝ := fun s ↦ ‖psiChar x s.2‖ with hG
  set P : ℕ → ℝ := fun d ↦ ∑ χ : DirichletCharacter ℂ d with χ.IsPrimitive, ‖psiChar x χ‖
    with hP
  have hL0 : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_natCast_nonneg _
  have hq : ∀ q ∈ Icc 1 Q, EPsi x q ≤
      ((q.totient : ℝ))⁻¹ * ∑ d ∈ q.divisors with 2 ≤ d, P d + Q * Real.log (⌊x⌋₊ : ℝ) := by
    intro q hq
    have hq' := mem_Icc.1 hq
    have : NeZero q := ⟨by omega⟩
    refine (EPsi_le_primitive x).trans (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact sum_ne_one_le_sum_divisors G fun s ↦ norm_nonneg _
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq'.2) hL0
  refine (sum_le_sum hq).trans ?_
  rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
  refine add_le_add (sum_divisors_weight_le Q P fun d ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) ?_
  rw [sq, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simp

end ElliottHalberstam
