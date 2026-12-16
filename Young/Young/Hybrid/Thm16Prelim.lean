/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.MainAssembly
import Young.Hybrid.SInftyTotal
import Young.Hybrid.SInftyBox
import Young.Hybrid.ConductorSplit
import Young.Hybrid.Reduction

/-!
# Preliminaries for the assembly of Theorem 1.6

* Lemma T upwards: a bound at height `T' ≥ T` gives one at height `T`, losing a factor `4`.
* For `Y < 1` the small-conductor pieces vanish.
* The smooth sum only sees `α` on pairs coprime to `k`.
-/

open Finset Complex MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {Θ : ThetaSel}

/-- **Lemma T, upwards**: for `0 < T ≤ T'`, `Δ_Θ(Q, k, T, N) ≤ 4 Δ_Θ(Q, k, T', N)`. -/
theorem youngBound_shift_T_up {Q : ℝ} {k : ℕ} {T T' N D : ℝ} (hT : 0 < T) (hTT : T ≤ T')
    (hD : 0 ≤ D) (h : YoungBound Θ Q k T' N D) : YoungBound Θ Q k T N (4 * D) := by
  intro γ
  have hT' : 0 < T' := hT.trans_le hTT
  set F := famG Θ Q k N γ with hF
  have hFc : Continuous F := continuous_famG Q k N γ
  set A := D * ∑ x ∈ pairs N, ‖γ x‖ ^ 2 with hA
  have hA0 : 0 ≤ A := mul_nonneg hD (sum_nonneg fun _ _ ↦ by positivity)
  have hJcov : T / 2 ≤ ((1 : ℕ) : ℝ) * (T' / 2) := by push_cast; linarith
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
  have hL := integral_le_blocks hT' h γ (-T) (T / 2) (by positivity) 1 hJcov
  have hR := integral_le_blocks hT' h γ (T / 2) (T / 2) (by positivity) 1 hJcov
  rw [youngSum_eq_famG]
  calc ∫ t in dyadic T, F t ≤ ((1 : ℕ) : ℝ) * A + ((1 : ℕ) : ℝ) * A :=
        hsplit.trans (add_le_add hL hR)
    _ ≤ 4 * D * ∑ x ∈ pairs N, ‖γ x‖ ^ 2 := by rw [hA]; push_cast; nlinarith

/-! ### Vanishing for `Y < 1` -/

theorem aSmall_eq_zero_of_lt_one {Q Y : ℝ} (hY : Y < 1) (k : ℕ) (u v : ℕ × ℕ) :
    aSmall Q Y k u v = 0 := by
  classical
  unfold aSmall
  refine sum_eq_zero fun x hx ↦ sum_eq_zero fun r hr ↦ if_neg fun h ↦ ?_
  have h1 := h.1
  have hx1 : 1 ≤ x.1 := (mem_allPrim.1 hx).1.1
  have hr1 : 1 ≤ r := one_le_of_mem_moduliW hr
  have : (1 : ℝ) ≤ ((x.1 * r : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  linarith

theorem smallPart_eq_zero_of_lt_one (w : YWeight) {Q T N Y : ℝ} (hY : Y < 1) (k : ℕ)
    (α : ℕ × ℕ → ℂ) (F : ℕ → ℕ → ℕ → ℂ) : smallPart w Q T N Y k α F = 0 := by
  classical
  unfold smallPart
  refine sum_eq_zero fun x hx ↦ sum_eq_zero fun r hr ↦ sum_eq_zero fun u _ ↦
    sum_eq_zero fun v _ ↦ ?_
  rw [if_neg fun h ↦ ?_, zero_mul]
  have h1 := h.1
  have hx1 : 1 ≤ x.1 := (mem_allPrim.1 hx).1.1
  have hr1 : 1 ≤ r := one_le_of_mem_moduliW hr
  have : (1 : ℝ) ≤ ((x.1 * r : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  linarith

theorem div_lt_one_of_lt_one {Y : ℝ} (hY : Y < 1) (g : ℕ) : Y / g < 1 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp
  · have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    rcases le_or_gt Y 0 with h0 | h0
    · exact (div_nonpos_of_nonpos_of_nonneg h0 (by positivity)).trans_lt one_pos
    · exact (div_le_self h0.le hg1).trans_lt hY

theorem wGen_eq_zero {B k g m₁ m₂ : ℕ} {h : ℕ → ℕ → ℕ → ℂ}
    (hh : ∀ d r c, 1 ≤ d → 1 ≤ r → 1 ≤ c → h d r c = 0) : wGen B k g m₁ m₂ h = 0 := by
  classical
  unfold wGen
  refine sum_eq_zero fun d hd ↦ ?_
  rw [sum_eq_zero fun r hr ↦ sum_eq_zero fun x hx ↦ ?_, mul_zero]
  split_ifs
  · rw [hh d r x.1 (Nat.pos_of_mem_divisors hd) (mem_Icc.1 hr).1 (mem_allPrim.1 hx).1.1, mul_zero]
  · rfl

theorem RD_eq_zero_of_lt_one (w : YWeight) {T Y : ℝ} (hY : Y < 1) (k B g m₁ m₂ : ℕ) :
    RD w T Y k B g m₁ m₂ = 0 := by
  unfold RD
  rw [wGen_eq_zero fun d r c hd hr hc ↦ ?_, mul_zero]
  unfold hDw
  have h1 : ¬ ((c * (d * r) : ℕ) : ℝ) ≤ Y := by
    have : (1 : ℝ) ≤ ((c * (d * r) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    linarith
  have h2 : ¬ ((r * c : ℕ) : ℝ) ≤ Y / g := by
    have : (1 : ℝ) ≤ ((r * c : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    linarith [div_lt_one_of_lt_one hY g]
  rw [if_neg h1, if_neg h2, sub_zero]

theorem ROm_eq_zero_of_lt_one (w : YWeight) {Q T Y : ℝ} (hY : Y < 1) (k B : ℕ) (J₀ : ℕ → ℕ)
    (g m₁ m₂ : ℕ) : ROm w Q T Y k B J₀ g m₁ m₂ = 0 := by
  unfold ROm
  split_ifs
  · rw [wGen_eq_zero fun d r c hd hr hc ↦ ?_, mul_zero]
    unfold hOm
    refine sum_eq_zero fun j _ ↦ if_neg fun h ↦ ?_
    have : (1 : ℝ) ≤ ((r * c : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    linarith [h.2, div_lt_one_of_lt_one hY g]
  · rfl

theorem pairSumR_eq_zero {N : ℝ} {α : ℕ × ℕ → ℂ} {R : ℕ → ℕ → ℕ → ℂ}
    (hR : ∀ g m₁ m₂, R g m₁ m₂ = 0) : pairSumR N α R = 0 := by
  unfold pairSumR
  simp [hR]

/-! ### The smooth sum only sees `α` on pairs coprime to `k` -/

theorem lam1_eq_zero_of_not_coprime {q k : ℕ} (ψ : DirichletCharacter ℂ (q * k)) (t : ℝ)
    {p : ℕ × ℕ} (hp : ¬ Nat.Coprime (p.1 * p.2) k) : lam1 ψ t p = 0 := by
  unfold lam1
  rw [Nat.coprime_mul_iff_left, not_and_or] at hp
  rcases hp with h | h
  · have : ψ p.1 = 0 := by
      refine MulChar.map_nonunit _ fun hu ↦ h ?_
      rw [ZMod.isUnit_iff_coprime] at hu
      exact Nat.Coprime.coprime_dvd_right (Dvd.intro_left q rfl) hu
    rw [this, zero_mul, zero_mul]
  · have : ψ p.2 = 0 := by
      refine MulChar.map_nonunit _ fun hu ↦ h ?_
      rw [ZMod.isUnit_iff_coprime] at hu
      exact Nat.Coprime.coprime_dvd_right (Dvd.intro_left q rfl) hu
    rw [this, _root_.map_zero, mul_zero, zero_mul]

theorem smoothSum_congr (w : YWeight) (Q : ℝ) (k : ℕ) (T N : ℝ) {α α' : ℕ × ℕ → ℂ}
    (h : ∀ p ∈ pairs N, Nat.Coprime (p.1 * p.2) k → α p = α' p) :
    smoothSum w Q k T N α = smoothSum w Q k T N α' := by
  unfold smoothSum smoothG
  congr 1
  funext t
  congr 1
  refine sum_congr rfl fun q _ ↦ ?_
  congr 1
  refine sum_congr rfl fun ψ _ ↦ ?_
  congr 3
  refine sum_congr rfl fun p hp ↦ ?_
  by_cases hc : Nat.Coprime (p.1 * p.2) k
  · rw [h p hp hc]
  · rw [lam1_eq_zero_of_not_coprime ψ t hc, mul_zero, mul_zero]

end Young.Hybrid
