/-
The bilinear form of the large sieve for Dirichlet characters.
-/
import ElliottHalberstam.LargeSieveCharacters

/-!
# The bilinear large sieve for Dirichlet characters

Bombieri–Vinogradov applies the large sieve to products of two character sums
(the type II sums of Vaughan's identity).  By Cauchy–Schwarz, the large sieve for characters gives

`∑_{q ≤ Q} (q/φ(q)) ∑*_{χ mod q} |∑_{m < K} a_m χ(K₀ + m)| · |∑_{n < N} b_n χ(N₀ + n)|`
`  ≤ √(4K + 5Q² + 4) · √(4N + 5Q² + 4) · ‖a‖₂ ‖b‖₂`

(`bilinear_largeSieve_characters`).
-/

open Finset

namespace ElliottHalberstam

open scoped Classical in
/-- **The bilinear large sieve for Dirichlet characters.** -/
theorem bilinear_largeSieve_characters {Q : ℕ} (hQ : 1 ≤ Q) (K₀ N₀ : ℤ) (K N : ℕ)
    (a b : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ m ∈ range K, a m * χ ((K₀ + m : ℤ) : ZMod q)‖ *
            ‖∑ n ∈ range N, b n * χ ((N₀ + n : ℤ) : ZMod q)‖ ≤
      √(4 * K + 5 * (Q : ℝ) ^ 2 + 4) * √(4 * N + 5 * (Q : ℝ) ^ 2 + 4) *
        (√(∑ m ∈ range K, ‖a m‖ ^ 2) * √(∑ n ∈ range N, ‖b n‖ ^ 2)) := by
  set A : ∀ q : ℕ, DirichletCharacter ℂ q → ℝ := fun q χ ↦
    ‖∑ m ∈ range K, a m * χ ((K₀ + m : ℤ) : ZMod q)‖ with hA
  set B : ∀ q : ℕ, DirichletCharacter ℂ q → ℝ := fun q χ ↦
    ‖∑ n ∈ range N, b n * χ ((N₀ + n : ℤ) : ZMod q)‖ with hB
  set w : ℕ → ℝ := fun q ↦ (q : ℝ) / q.totient with hw
  have hw0 : ∀ q, 0 ≤ w q := fun q ↦ by positivity
  have hSA : ∀ q, 0 ≤ ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, A q χ ^ 2 :=
    fun q ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSB : ∀ q, 0 ≤ ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, B q χ ^ 2 :=
    fun q ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hLA := largeSieve_characters hQ K₀ K a
  have hLB := largeSieve_characters hQ N₀ N b
  calc ∑ q ∈ Icc 1 Q, w q * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, A q χ * B q χ
      ≤ ∑ q ∈ Icc 1 Q, √(w q * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, A q χ ^ 2) *
          √(w q * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, B q χ ^ 2) := by
        refine sum_le_sum fun q _ ↦ ?_
        rw [Real.sqrt_mul (hw0 q), Real.sqrt_mul (hw0 q), mul_mul_mul_comm,
          Real.mul_self_sqrt (hw0 q)]
        exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (hw0 q)
    _ ≤ √(∑ q ∈ Icc 1 Q, w q * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, A q χ ^ 2) *
          √(∑ q ∈ Icc 1 Q, w q * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, B q χ ^ 2) :=
        Real.sum_sqrt_mul_sqrt_le _ (fun q ↦ mul_nonneg (hw0 q) (hSA q))
          (fun q ↦ mul_nonneg (hw0 q) (hSB q))
    _ ≤ √((4 * K + 5 * (Q : ℝ) ^ 2 + 4) * ∑ m ∈ range K, ‖a m‖ ^ 2) *
          √((4 * N + 5 * (Q : ℝ) ^ 2 + 4) * ∑ n ∈ range N, ‖b n‖ ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hLA) (Real.sqrt_le_sqrt hLB) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        ring

end ElliottHalberstam
