/-
The primitive character sums for the large moduli, by a dyadic decomposition.
-/
import ElliottHalberstam.PrimitiveSum

/-!
# The large moduli

The weight `q/φ(q)` in the large sieve is traded for the weight `1/φ(d)` of the reduction to
primitive characters on dyadic ranges `D < d ≤ 2D`, where `1/φ(d) ≤ (1/D) · d/φ(d)`
(`block_moduli_le`).  Summing the blocks `D = 2^j Q₁` gives the bound for `Q₁ < d ≤ Q`
(`sum_large_moduli_le`).
-/

open Finset ArithmeticFunction

namespace ElliottHalberstam

open scoped Classical in
/-- `P_N(d) = ∑*_{χ mod d} |∑_{n ≤ N} Λ(n) χ(n)|`, the sum over the primitive characters mod `d`. -/
noncomputable def primSum (N d : ℕ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ d with χ.IsPrimitive, ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * χ (n : ZMod d)‖

theorem primSum_nonneg (N d : ℕ) : 0 ≤ primSum N d :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

/-- The bound for one dyadic block of moduli. -/
noncomputable def moduliBlockBound (D Q₁ U V N : ℕ) : ℝ :=
  4 * D * ∑ e ∈ Ioc 0 V, Λ e + 8 * (D : ℝ) ^ 2 * (U * (Real.log N + ∑ e ∈ Ioc 0 V, Λ e)) +
    (Nat.log 2 N + 1 : ℕ) * ((2 + Real.log ((N : ℝ) + 1)) * (Real.log N *
      (14 * N / Q₁ + 18 * N / √(V : ℝ) + 16 * N / √(U : ℝ) + 20 * D * √(N : ℝ))))

/-- One dyadic block: `∑_{D < d ≤ 2D} P_N(d)/φ(d) ≤ moduliBlockBound D D U V N`. -/
theorem block_moduli_le {D U V : ℕ} (hD : 1 ≤ D) (hU : 1 ≤ U) (hV : 1 ≤ V) (N : ℕ) :
    ∑ d ∈ Ioc D (2 * D), ((d.totient : ℝ))⁻¹ * primSum N d ≤ moduliBlockBound D D U V N := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have h := sum_primitive_psi_le (Q := 2 * D) (by omega) hU hV N
  have h1 : ∑ d ∈ Ioc D (2 * D), ((d.totient : ℝ))⁻¹ * primSum N d ≤
      ∑ d ∈ Icc 2 (2 * D), (1 / (D : ℝ)) * ((d : ℝ) / d.totient * primSum N d) := by
    refine (sum_le_sum fun d hd ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
      (fun d hd ↦ by simp only [mem_Ioc, mem_Icc] at hd ⊢; omega) fun d _ _ ↦
        mul_nonneg (by positivity) (mul_nonneg (by positivity) (primSum_nonneg N d)))
    have hd' := mem_Ioc.1 hd
    have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
    have hDd : (D : ℝ) ≤ d := by exact_mod_cast hd'.1.le
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (primSum_nonneg N d)
    rw [one_div, inv_mul_eq_div, div_div, inv_eq_one_div, div_le_div_iff₀ hφ (by positivity)]
    nlinarith
  rw [← mul_sum] at h1
  have h2 : (1 / (D : ℝ)) * ∑ d ∈ Icc 2 (2 * D), (d : ℝ) / d.totient * primSum N d ≤
      (1 / (D : ℝ)) * (((2 * D : ℕ) : ℝ) ^ 2 * ∑ e ∈ Ioc 0 V, Λ e +
        ((2 * D : ℕ) : ℝ) ^ 3 * (U * (Real.log N + ∑ e ∈ Ioc 0 V, Λ e)) +
        (Nat.log 2 N + 1 : ℕ) * typeIIBlockBound (2 * D) U V N) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  refine h1.trans (h2.trans (le_of_eq ?_))
  unfold moduliBlockBound typeIIBlockBound
  push_cast
  field_simp
  ring

theorem moduliBlockBound_mono {D Q Q₁ : ℕ} (hQ₁ : 1 ≤ Q₁) (h₁ : Q₁ ≤ D) (h₂ : D ≤ Q)
    (U V N : ℕ) : moduliBlockBound D D U V N ≤ moduliBlockBound Q Q₁ U V N := by
  have hψ0 : 0 ≤ ∑ e ∈ Ioc 0 V, Λ e := sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hL1 : 0 ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hDQ : (D : ℝ) ≤ Q := by exact_mod_cast h₂
  have hQ₁D : (Q₁ : ℝ) ≤ D := by exact_mod_cast h₁
  have hQ₁pos : (0 : ℝ) < Q₁ := by exact_mod_cast hQ₁
  unfold moduliBlockBound
  have e1 : 14 * (N : ℝ) / D ≤ 14 * N / Q₁ :=
    div_le_div_of_nonneg_left (by positivity) hQ₁pos hQ₁D
  gcongr

theorem moduliBlockBound_nonneg (D Q₁ U V N : ℕ) : 0 ≤ moduliBlockBound D Q₁ U V N := by
  have hψ0 : 0 ≤ ∑ e ∈ Ioc 0 V, Λ e := sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hL1 : 0 ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  unfold moduliBlockBound
  positivity

/-- **The large moduli.**  For `Q₁, U, V ≥ 1`,
`∑_{Q₁ < d ≤ Q} P_N(d)/φ(d) ≤ (log₂ Q + 1) · moduliBlockBound Q Q₁ U V N`. -/
theorem sum_large_moduli_le {Q₁ U V : ℕ} (hQ₁ : 1 ≤ Q₁) (hU : 1 ≤ U) (hV : 1 ≤ V) (Q N : ℕ) :
    ∑ d ∈ Ioc Q₁ Q, ((d.totient : ℝ))⁻¹ * primSum N d ≤
      (Nat.log 2 Q + 1 : ℕ) * moduliBlockBound Q Q₁ U V N := by
  set J : ℕ := Nat.log 2 Q + 1 with hJ
  have hQJ : Q ≤ 2 ^ J * Q₁ :=
    (Nat.lt_pow_succ_log_self (by norm_num) Q).le.trans (Nat.le_mul_of_pos_right _ (by omega))
  set f : ℕ → ℝ := fun d ↦ if d ≤ Q then ((d.totient : ℝ))⁻¹ * primSum N d else 0 with hf
  have hf0 : ∀ d, 0 ≤ f d := fun d ↦ by
    simp only [hf]; split_ifs
    · exact mul_nonneg (by positivity) (primSum_nonneg N d)
    · exact le_rfl
  have hfle : ∀ d, f d ≤ ((d.totient : ℝ))⁻¹ * primSum N d := fun d ↦ by
    simp only [hf]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (primSum_nonneg N d)
  calc ∑ d ∈ Ioc Q₁ Q, ((d.totient : ℝ))⁻¹ * primSum N d
      = ∑ d ∈ Ioc Q₁ Q, f d :=
        sum_congr rfl fun d hd ↦ by simp only [hf, if_pos (mem_Ioc.1 hd).2]
    _ ≤ ∑ d ∈ Ioc Q₁ (2 ^ J * Q₁), f d :=
        sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl hQJ) fun d _ _ ↦ hf0 d
    _ = ∑ j ∈ range J, ∑ d ∈ Ioc (2 ^ j * Q₁) (2 * (2 ^ j * Q₁)), f d := (sum_dyadic f Q₁ J).symm
    _ ≤ ∑ _j ∈ range J, moduliBlockBound Q Q₁ U V N := by
        refine sum_le_sum fun j _ ↦ ?_
        set D := 2 ^ j * Q₁ with hD
        have hQ₁D : Q₁ ≤ D := Nat.le_mul_of_pos_left Q₁ (by positivity)
        rcases le_or_gt Q D with hQD | hDQ
        · refine le_of_eq_of_le (sum_eq_zero fun d hd ↦ ?_) (moduliBlockBound_nonneg _ _ _ _ _)
          have : ¬ d ≤ Q := by have := (mem_Ioc.1 hd).1; omega
          simp only [hf, if_neg this]
        · exact (sum_le_sum fun d _ ↦ hfle d).trans
            ((block_moduli_le (hQ₁.trans hQ₁D) hU hV N).trans
              (moduliBlockBound_mono hQ₁ hQ₁D hDQ.le U V N))
    _ = (J : ℕ) * moduliBlockBound Q Q₁ U V N := by rw [sum_const, card_range, nsmul_eq_mul]

end ElliottHalberstam
