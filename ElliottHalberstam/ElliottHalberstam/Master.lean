/-
The explicit inequality behind Bombieri–Vinogradov.
-/
import ElliottHalberstam.LargeModuli
import ElliottHalberstam.Reduction
import ElliottHalberstam.SmallModuli

/-!
# The explicit inequality behind Bombieri–Vinogradov

For all real `x`, `N = ⌊x⌋` and natural numbers `Q, Q₁, U, V ≥ 1`,

`∑_{q ≤ Q} E_ψ(x; q) ≤ (∑_{k ≤ Q} 1/φ(k)) · (∑_{2 ≤ d ≤ Q₁} d E_ψ(x; d)`
`    + (log₂ Q + 1) · moduliBlockBound Q Q₁ U V N) + Q² log N`

(`sum_EPsi_le_master`).  The moduli `d ≤ Q₁` are left as error terms `E_ψ(x; d)`, to be bounded
by the Siegel–Walfisz theorem; everything else is explicit.  No hypothesis is used here.
-/

open Finset ArithmeticFunction

namespace ElliottHalberstam

open scoped Classical in
/-- The small moduli: `P_N(d)/φ(d) ≤ d E_ψ(x; d)` for `d ≥ 2`, where `N = ⌊x⌋`. -/
theorem primSum_small_le {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    ((d.totient : ℝ))⁻¹ * primSum ⌊x⌋₊ d ≤ d * EPsi x d := by
  have : NeZero d := ⟨by omega⟩
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hE : 0 ≤ EPsi x d := EPsi_nonneg x d
  have h1 : primSum ⌊x⌋₊ d ≤ ∑ _χ : DirichletCharacter ℂ d with _χ.IsPrimitive,
      (d.totient : ℝ) * EPsi x d := by
    refine sum_le_sum fun χ hχ ↦ ?_
    exact norm_psiChar_le (ne_one_of_isPrimitive hd (mem_filter.1 hχ).2) x
  rw [sum_const, nsmul_eq_mul] at h1
  have hc : ((((univ : Finset (DirichletCharacter ℂ d)).filter (·.IsPrimitive)).card : ℕ) : ℝ)
      ≤ d.totient := by exact_mod_cast card_primitive_le d
  have hφd : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  calc ((d.totient : ℝ))⁻¹ * primSum ⌊x⌋₊ d
      ≤ ((d.totient : ℝ))⁻¹ * ((d.totient : ℝ) * ((d.totient : ℝ) * EPsi x d)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (d.totient : ℝ) * EPsi x d := by field_simp
    _ ≤ d * EPsi x d := mul_le_mul_of_nonneg_right hφd hE

open scoped Classical in
/-- **The explicit inequality behind Bombieri–Vinogradov.** -/
theorem sum_EPsi_le_master (x : ℝ) (Q : ℕ) {Q₁ U V : ℕ} (hQ₁ : 1 ≤ Q₁) (hU : 1 ≤ U)
    (hV : 1 ≤ V) :
    ∑ q ∈ Icc 1 Q, EPsi x q ≤
      (∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹) *
        (∑ d ∈ Icc 2 Q₁, (d : ℝ) * EPsi x d +
          (Nat.log 2 Q + 1 : ℕ) * moduliBlockBound Q Q₁ U V ⌊x⌋₊) +
      (Q : ℝ) ^ 2 * Real.log (⌊x⌋₊ : ℝ) := by
  refine (sum_EPsi_le_primitive x Q).trans (add_le_add ?_ le_rfl)
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ ↦ by positivity)
  have hg0 : ∀ d, 0 ≤ ((d.totient : ℝ))⁻¹ * primSum ⌊x⌋₊ d := fun d ↦
    mul_nonneg (by positivity) (primSum_nonneg _ d)
  have hdisj : Disjoint (Icc 2 Q₁) (Ioc Q₁ Q) := by
    rw [disjoint_left]; intro d h1 h2
    simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  calc ∑ d ∈ Icc 2 Q, ((d.totient : ℝ))⁻¹ *
        ∑ χ : DirichletCharacter ℂ d with χ.IsPrimitive, ‖psiChar x χ‖
      = ∑ d ∈ Icc 2 Q, ((d.totient : ℝ))⁻¹ * primSum ⌊x⌋₊ d := rfl
    _ ≤ ∑ d ∈ Icc 2 Q₁ ∪ Ioc Q₁ Q, ((d.totient : ℝ))⁻¹ * primSum ⌊x⌋₊ d :=
        sum_le_sum_of_subset_of_nonneg (fun d hd ↦ by
          simp only [mem_union, mem_Icc, mem_Ioc] at hd ⊢; omega) fun d _ _ ↦ hg0 d
    _ = ∑ d ∈ Icc 2 Q₁, ((d.totient : ℝ))⁻¹ * primSum ⌊x⌋₊ d +
          ∑ d ∈ Ioc Q₁ Q, ((d.totient : ℝ))⁻¹ * primSum ⌊x⌋₊ d := sum_union hdisj
    _ ≤ _ := add_le_add (sum_le_sum fun d hd ↦ primSum_small_le (mem_Icc.1 hd).1 x)
        (sum_large_moduli_le hQ₁ hU hV Q ⌊x⌋₊)

end ElliottHalberstam
