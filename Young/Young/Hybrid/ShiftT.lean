/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.MonoN

/-!
# Lemma T: shifting the height `t`

Translating `t ↦ t + c` multiplies `λ_{χθ,t}(a, b)` by the unimodular `(a/b)^{ic}`, which can be
moved into the coefficients (`famG_add`). Covering `T/2 ≤ |t| ≤ T` by `≤ 2(T/T' + 1)`
translates of `[T'/2, T']` gives

`youngBound_shift_T`: if `Δ_Θ(Q, k, T', N) ≤ D` and `0 < T' ≤ T`, then
`Δ_Θ(Q, k, T, N) ≤ 4 (T/T') D`.

The blueprint uses this to bound `X_eff Δ(R, ℓ, U, M)` with `X_eff < 1` (main-term section, bound
on `S⁽⁰⁾_{∞,2}`) and to move `|τ| ≤ 1` to height `≥ 1`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

/-- `(a/b)^{ic} = e^{ic(log a − log b)}`. -/
noncomputable def eitPair (c : ℝ) (x : ℕ × ℕ) : ℂ :=
  Complex.exp ((c * (Real.log x.1 - Real.log x.2) : ℝ) * Complex.I)

theorem norm_eitPair (c : ℝ) (x : ℕ × ℕ) : ‖eitPair c x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The coefficients twisted by `(a/b)^{ic}`. -/
noncomputable def shiftCoeff (c : ℝ) (γ : ℕ × ℕ → ℂ) (x : ℕ × ℕ) : ℂ := γ x * eitPair c x

theorem norm_shiftCoeff (c : ℝ) (γ : ℕ × ℕ → ℂ) (x : ℕ × ℕ) : ‖shiftCoeff c γ x‖ = ‖γ x‖ := by
  rw [shiftCoeff, norm_mul, norm_eitPair, mul_one]

theorem lam_add {q k : ℕ} (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k) (t c : ℝ)
    (x : ℕ × ℕ) : lam χ θ (t + c) x = eitPair c x * lam χ θ t x := by
  unfold lam eitPair
  rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem lamΘ_add (Θ : ThetaSel) {q k : ℕ} (χ : DirichletCharacter ℂ q)
    (θ : DirichletCharacter ℂ k) (t c : ℝ) (x : ℕ × ℕ) :
    lamΘ Θ χ θ (t + c) x = eitPair c x * lamΘ Θ χ θ t x := by
  classical
  unfold lamΘ
  split_ifs
  · exact lam_add χ θ t c x
  · simp

variable {Θ : ThetaSel}

/-- Translation in `t` moves into the coefficients. -/
theorem famG_add (Q : ℝ) (k : ℕ) (N : ℝ) (γ : ℕ × ℕ → ℂ) (t c : ℝ) :
    famG Θ Q k N γ (t + c) = famG Θ Q k N (shiftCoeff c γ) t := by
  unfold famG
  refine sum_congr rfl fun q _ ↦ sum_congr rfl fun χ _ ↦ sum_congr rfl fun θ _ ↦ ?_
  congr 2
  refine sum_congr rfl fun x _ ↦ ?_
  rw [lamΘ_add, shiftCoeff]
  ring

/-- One block: `∫_{T'/2}^{T'} famG(t + c) dt ≤ D ‖γ‖²`. -/
theorem integral_block_le {Q : ℝ} {k : ℕ} {T' N D : ℝ} (hT' : 0 < T')
    (h : YoungBound Θ Q k T' N D) (γ : ℕ × ℕ → ℂ) (c : ℝ) :
    ∫ t in (T' / 2)..T', famG Θ Q k N γ (t + c) ≤ D * ∑ x ∈ pairs N, ‖γ x‖ ^ 2 := by
  have hc : Continuous (famG Θ Q k N (shiftCoeff c γ)) := continuous_famG Q k N _
  simp_rw [famG_add]
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hsub : Set.Ioc (T' / 2) T' ⊆ dyadic T' := by
    intro t ht
    have h0 : 0 < t := by linarith [ht.1]
    show T' / 2 ≤ |t| ∧ |t| ≤ T'
    rw [abs_of_pos h0]
    exact ⟨ht.1.le, ht.2⟩
  have h1 : ∫ t in Set.Ioc (T' / 2) T', famG Θ Q k N (shiftCoeff c γ) t ≤
      ∫ t in dyadic T', famG Θ Q k N (shiftCoeff c γ) t :=
    setIntegral_mono_set (integrableOn_dyadic hc T')
      (Filter.Eventually.of_forall fun t ↦ famG_nonneg Q k N _ t) hsub.eventuallyLE
  have h2 := h (shiftCoeff c γ)
  rw [youngSum_eq_famG] at h2
  simp_rw [norm_shiftCoeff] at h2
  exact h1.trans h2

/-- Covering `[a, a + L]` by `J ≥ 2L/T'` blocks of length `T'/2`. -/
theorem integral_le_blocks {Q : ℝ} {k : ℕ} {T' N D : ℝ} (hT' : 0 < T')
    (h : YoungBound Θ Q k T' N D) (γ : ℕ × ℕ → ℂ) (a L : ℝ) (hL : 0 ≤ L) (J : ℕ)
    (hJ : L ≤ J * (T' / 2)) :
    ∫ t in a..a + L, famG Θ Q k N γ t ≤ J * (D * ∑ x ∈ pairs N, ‖γ x‖ ^ 2) := by
  set F := famG Θ Q k N γ with hF
  have hFc : Continuous F := continuous_famG Q k N γ
  set s := T' / 2 with hs
  have hs0 : 0 < s := by positivity
  have h1 : ∫ t in a..a + L, F t ≤ ∫ t in a..a + J * s, F t :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun t ↦ famG_nonneg Q k N γ t)
      (hFc.intervalIntegrable _ _)
  have h2 : ∫ t in a..a + J * s, F t =
      ∑ j ∈ range J, ∫ t in (a + j * s)..(a + (j + 1) * s), F t := by
    have := intervalIntegral.sum_integral_adjacent_intervals (f := F) (μ := volume)
      (a := fun j : ℕ ↦ a + j * s) (n := J) fun j _ ↦ hFc.intervalIntegrable _ _
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero] at this
    rw [← this]
  have h3 : ∀ j : ℕ, ∫ t in (a + j * s)..(a + (j + 1) * s), F t =
      ∫ t in (T' / 2)..T', F (t + (a + (j - 1) * s)) := by
    intro j
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> rw [hs] <;> ring
  rw [h2] at h1
  refine h1.trans ?_
  calc ∑ j ∈ range J, ∫ t in (a + j * s)..(a + (j + 1) * s), F t
      ≤ ∑ _j ∈ range J, D * ∑ x ∈ pairs N, ‖γ x‖ ^ 2 :=
        sum_le_sum fun j _ ↦ by rw [h3]; exact integral_block_le hT' h γ _
    _ = J * (D * ∑ x ∈ pairs N, ‖γ x‖ ^ 2) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **Lemma T.** `Δ_Θ(Q, k, T, N) ≤ 4 (T/T') Δ_Θ(Q, k, T', N)` for `0 < T' ≤ T`. -/
theorem youngBound_shift_T {Q : ℝ} {k : ℕ} {T T' N D : ℝ} (hT' : 0 < T') (hTT : T' ≤ T)
    (hD : 0 ≤ D) (h : YoungBound Θ Q k T' N D) : YoungBound Θ Q k T N (4 * (T / T') * D) := by
  intro γ
  have hT : 0 < T := hT'.trans_le hTT
  set F := famG Θ Q k N γ with hF
  have hFc : Continuous F := continuous_famG Q k N γ
  set A := D * ∑ x ∈ pairs N, ‖γ x‖ ^ 2 with hA
  have hA0 : 0 ≤ A := mul_nonneg hD (sum_nonneg fun _ _ ↦ by positivity)
  set J : ℕ := ⌈T / T'⌉₊ with hJ
  have hJle : (J : ℝ) ≤ T / T' + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hJcov : T / 2 ≤ J * (T' / 2) := by
    rw [show T / 2 = T / T' * (T' / 2) by field_simp]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  -- Split `dyadic T` into its two halves.
  have hsplit : ∫ t in dyadic T, F t ≤
      (∫ t in (-T)..(-T + T / 2), F t) + ∫ t in (T / 2)..(T / 2 + T / 2), F t := by
    have hsub : dyadic T ⊆ Set.Icc (-T) (-T / 2) ∪ Set.Icc (T / 2) T := by
      intro t ht
      replace ht : T / 2 ≤ |t| ∧ |t| ≤ T := ht
      rcases le_or_gt 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at ht; exact Or.inr ⟨ht.1, ht.2⟩
      · rw [abs_of_neg h0] at ht; exact Or.inl ⟨by linarith, by linarith⟩
    have hdisj : Disjoint (Set.Icc (-T) (-T / 2)) (Set.Icc (T / 2) T) := by
      rw [Set.disjoint_left]
      intro t h1 h2
      linarith [h1.2, h2.1]
    have e1 : ∫ t in Set.Icc (-T) (-T / 2) ∪ Set.Icc (T / 2) T, F t =
        (∫ t in Set.Icc (-T) (-T / 2), F t) + ∫ t in Set.Icc (T / 2) T, F t :=
      setIntegral_union hdisj measurableSet_Icc (hFc.integrableOn_Icc (μ := volume))
        (hFc.integrableOn_Icc (μ := volume))
    have hle := setIntegral_mono_set
      ((hFc.integrableOn_Icc (μ := volume)).union (hFc.integrableOn_Icc (μ := volume)))
      (Filter.Eventually.of_forall fun t ↦ famG_nonneg Q k N γ t) hsub.eventuallyLE
    rw [e1] at hle
    refine hle.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    congr 2 <;> ring_nf
  have hL := integral_le_blocks hT' h γ (-T) (T / 2) (by positivity) J hJcov
  have hR := integral_le_blocks hT' h γ (T / 2) (T / 2) (by positivity) J hJcov
  rw [youngSum_eq_famG]
  calc ∫ t in dyadic T, F t ≤ J * A + J * A := hsplit.trans (add_le_add hL hR)
    _ ≤ (T / T' + 1) * A + (T / T' + 1) * A := by gcongr
    _ ≤ 4 * (T / T') * A := by
        have : 1 ≤ T / T' := (one_le_div hT').2 hTT
        nlinarith
    _ = 4 * (T / T') * D * ∑ x ∈ pairs N, ‖γ x‖ ^ 2 := by rw [hA]; ring

end Young.Hybrid
