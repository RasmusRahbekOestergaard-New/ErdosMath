/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.PairAvgBound
import Young.Hybrid.PairDecomp

/-!
# One outer tuple of Lemma 4.11 (Theorem 1.5, stage E2)

After `sum_pairs_lemma411`, an outer tuple contributes
`Σ_x Σ_{χ₁', ζ₁, χ₂', ζ₂} Σ_{r'} pairAvg_R(ν ↦ Σ_{k'} pairAvg_k(θ ↦ F))`.
`config_bound`: if every twisted bilinear form of the configuration `(r', k', γ, γ_k)` is bounded by
`B(r', k')` times the side norms, the contribution of the outer tuple is at most
`Σ_{r', k'} τ(r') τ(k') B(r', k') (Σ_{ν, θ} N₁)^{1/2} (Σ_{ν, θ} N₂)^{1/2}`.
-/

open Finset DirichletCharacter
open scoped ComplexConjugate

namespace Young.Hybrid

section linear

variable {R : ℕ} [NeZero R]

theorem pairAvg_add (H H' : DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) {r' : ℕ}
    (hr : r' ∣ R) :
    pairAvg (fun ν₁ ν₂ ↦ H ν₁ ν₂ + H' ν₁ ν₂) r' hr = pairAvg H r' hr + pairAvg H' r' hr := by
  unfold pairAvg
  simp only [mul_add, sum_add_distrib]

theorem pairAvg_zero {r' : ℕ} (hr : r' ∣ R) :
    pairAvg (fun _ _ : DirichletCharacter ℂ R ↦ (0 : ℂ)) r' hr = 0 := by
  unfold pairAvg; simp

theorem pairAvg_const_mul (c : ℂ) (H : DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ)
    {r' : ℕ} (hr : r' ∣ R) :
    pairAvg (fun ν₁ ν₂ ↦ c * H ν₁ ν₂) r' hr = c * pairAvg H r' hr := by
  unfold pairAvg
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun γ _ ↦ sum_congr rfl fun u _ ↦ sum_congr rfl fun ψ₁ _ ↦
    sum_congr rfl fun ψ₂ _ ↦ by ring

theorem pairAvg_sum {α : Type*} (s : Finset α)
    (H : α → DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) {r' : ℕ} (hr : r' ∣ R) :
    pairAvg (fun ν₁ ν₂ ↦ ∑ i ∈ s, H i ν₁ ν₂) r' hr = ∑ i ∈ s, pairAvg (H i) r' hr := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pairAvg_zero hr
  | insert a s ha ih =>
    simp only [sum_insert ha]
    rw [pairAvg_add, ih]

theorem pairAvgD_sum {α : Type*} (s : Finset α)
    (H : α → DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) (r' : ℕ)
    (hr : r' ∈ R.divisors) :
    pairAvgD R (fun ν₁ ν₂ ↦ ∑ i ∈ s, H i ν₁ ν₂) r' hr = ∑ i ∈ s, pairAvgD R (H i) r' hr := by
  unfold pairAvgD
  exact pairAvg_sum s H _

omit [NeZero R] in
theorem pairAvg_twist {r' : ℕ} [NeZero r'] {S : ℕ} [NeZero S] {s' : ℕ} (hs : s' ∣ S)
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ R → DirichletCharacter ℂ S →
      DirichletCharacter ℂ S → ℂ) (w₁ w₂ : DirichletCharacter ℂ r' → ℂ)
    (γ : DirichletCharacter ℂ R) (hr : r' ∣ R) :
    ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r', conj (w₁ ψ₁) * w₂ ψ₂ *
        pairAvg (H (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂)) s' hs =
      pairAvg (fun θ₁ θ₂ ↦ ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r',
        conj (w₁ ψ₁) * w₂ ψ₂ * H (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂) θ₁ θ₂) s' hs := by
  rw [pairAvg_sum]
  refine sum_congr rfl fun ψ₁ _ ↦ ?_
  rw [pairAvg_sum]
  refine sum_congr rfl fun ψ₂ _ ↦ ?_
  rw [pairAvg_const_mul]

end linear

/-- **The bound for one outer tuple**, for a kernel `H(ν₁, θ₁, ν₂, θ₂)` (the sum over the inner
data already carried out). -/
theorem config_bound {R k : ℕ} [NeZero R] [NeZero k]
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ k → DirichletCharacter ℂ R →
      DirichletCharacter ℂ k → ℂ)
    (N₁ N₂ : DirichletCharacter ℂ R → DirichletCharacter ℂ k → ℝ) (hN₁ : ∀ ν θ, 0 ≤ N₁ ν θ)
    (hN₂ : ∀ ν θ, 0 ≤ N₂ ν θ) (Bc : ℕ → ℕ → ℝ)
    (hB0 : ∀ r' ∈ R.divisors, ∀ k' ∈ k.divisors, 0 ≤ Bc r' k')
    (hH : ∀ r' (hr : r' ∈ R.divisors) k' (hk : k' ∈ k.divisors),
      haveI := neZero_of_dvd (Nat.dvd_of_mem_divisors hr)
      haveI := neZero_of_dvd (Nat.dvd_of_mem_divisors hk)
      ∀ (γ : DirichletCharacter ℂ R) (γk : DirichletCharacter ℂ k)
        (w₁ w₂ : DirichletCharacter ℂ r' → ℂ) (v₁ v₂ : DirichletCharacter ℂ k' → ℂ),
        (∀ ψ, ‖w₁ ψ‖ ≤ 1) → (∀ ψ, ‖w₂ ψ‖ ≤ 1) → (∀ φ, ‖v₁ φ‖ ≤ 1) → (∀ φ, ‖v₂ φ‖ ≤ 1) →
        ‖∑ φ₁, ∑ φ₂, conj (v₁ φ₁) * v₂ φ₂ * ∑ ψ₁, ∑ ψ₂, conj (w₁ ψ₁) * w₂ ψ₂ *
          H (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ₁)
            (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ₁)
            (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ₂)
            (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ₂)‖ ≤
        Bc r' k' *
          Real.sqrt (∑ φ, ∑ ψ, N₁ (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ)
            (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ)) *
          Real.sqrt (∑ φ, ∑ ψ, N₂ (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ)
            (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ))) :
    ‖∑ r' ∈ R.divisors.attach, pairAvgD R (fun ν₁ ν₂ ↦ ∑ k' ∈ k.divisors.attach,
        pairAvgD k (fun θ₁ θ₂ ↦ H ν₁ θ₁ ν₂ θ₂) k' k'.2) r' r'.2‖ ≤
      ∑ r' ∈ R.divisors, ∑ k' ∈ k.divisors, (#r'.divisors : ℝ) * (#k'.divisors : ℝ) * Bc r' k' *
        Real.sqrt (∑ ν, ∑ θ, N₁ ν θ) * Real.sqrt (∑ ν, ∑ θ, N₂ ν θ) := by
  rw [← sum_attach R.divisors]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r' _ ↦ ?_)
  rw [← sum_attach k.divisors]
  rw [pairAvgD_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k' _ ↦ ?_)
  obtain ⟨r', hr⟩ := r'
  obtain ⟨k', hk⟩ := k'
  have hr' := Nat.dvd_of_mem_divisors hr
  have hk' := Nat.dvd_of_mem_divisors hk
  haveI := neZero_of_dvd hr'
  haveI := neZero_of_dvd hk'
  have hB := hB0 r' hr k' hk
  have hτr : (∑ u : (ZMod r')ˣ, ‖cPrim r' u‖) ≤ (#r'.divisors : ℝ) := sum_norm_cPrim_le r'
  have hτk : (∑ u : (ZMod k')ˣ, ‖cPrim k' u‖) ≤ (#k'.divisors : ℝ) := sum_norm_cPrim_le k'
  have hCk : 0 ≤ ∑ u : (ZMod k')ˣ, ‖cPrim k' u‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hCr : 0 ≤ ∑ u : (ZMod r')ˣ, ‖cPrim r' u‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  simp only [pairAvgD]
  set n₁ : DirichletCharacter ℂ R → ℝ := fun ν ↦ Real.sqrt (∑ θ, N₁ ν θ)
  set n₂ : DirichletCharacter ℂ R → ℝ := fun ν ↦ Real.sqrt (∑ θ, N₂ ν θ)
  have outer := norm_pairAvg_le (fun ν₁ ν₂ ↦ pairAvg (fun θ₁ θ₂ ↦ H ν₁ θ₁ ν₂ θ₂) k' hk') hr' n₁ n₂
    (B := (∑ u : (ZMod k')ˣ, ‖cPrim k' u‖) * Bc r' k') (by positivity) ?_
  · refine outer.trans ?_
    have e1 : ∑ ν, n₁ ν ^ 2 = ∑ ν, ∑ θ, N₁ ν θ := by
      simp only [n₁, Real.sq_sqrt (sum_nonneg fun θ _ ↦ hN₁ _ θ)]
    have e2 : ∑ ν, n₂ ν ^ 2 = ∑ ν, ∑ θ, N₂ ν θ := by
      simp only [n₂, Real.sq_sqrt (sum_nonneg fun θ _ ↦ hN₂ _ θ)]
    rw [e1, e2]
    have s1 := Real.sqrt_nonneg (∑ ν, ∑ θ, N₁ ν θ)
    have s2 := Real.sqrt_nonneg (∑ ν, ∑ θ, N₂ ν θ)
    have := mul_le_mul hτr hτk hCk (by positivity)
    calc (∑ u : (ZMod r')ˣ, ‖cPrim r' u‖) * ((∑ u : (ZMod k')ˣ, ‖cPrim k' u‖) * Bc r' k') *
          Real.sqrt (∑ ν, ∑ θ, N₁ ν θ) * Real.sqrt (∑ ν, ∑ θ, N₂ ν θ)
        = ((∑ u : (ZMod r')ˣ, ‖cPrim r' u‖) * (∑ u : (ZMod k')ˣ, ‖cPrim k' u‖)) *
          (Bc r' k' * Real.sqrt (∑ ν, ∑ θ, N₁ ν θ) * Real.sqrt (∑ ν, ∑ θ, N₂ ν θ)) := by ring
      _ ≤ ((#r'.divisors : ℝ) * (#k'.divisors : ℝ)) *
          (Bc r' k' * Real.sqrt (∑ ν, ∑ θ, N₁ ν θ) * Real.sqrt (∑ ν, ∑ θ, N₂ ν θ)) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  · intro γ w₁ w₂ hw₁ hw₂
    rw [pairAvg_twist hk' (fun ν₁ ν₂ θ₁ θ₂ ↦ H ν₁ θ₁ ν₂ θ₂) w₁ w₂ γ hr']
    set n₁' : DirichletCharacter ℂ k → ℝ := fun θ ↦
      Real.sqrt (∑ ψ, N₁ (γ * changeLevel hr' ψ) θ)
    set n₂' : DirichletCharacter ℂ k → ℝ := fun θ ↦
      Real.sqrt (∑ ψ, N₂ (γ * changeLevel hr' ψ) θ)
    have inner := norm_pairAvg_le (fun θ₁ θ₂ ↦ ∑ ψ₁ : DirichletCharacter ℂ r',
      ∑ ψ₂ : DirichletCharacter ℂ r', conj (w₁ ψ₁) * w₂ ψ₂ *
        H (γ * changeLevel hr' ψ₁) θ₁ (γ * changeLevel hr' ψ₂) θ₂) hk' n₁' n₂' hB ?_
    · refine inner.trans (le_of_eq ?_)
      have e1 : ∑ θ, n₁' θ ^ 2 = ∑ ψ, n₁ (γ * changeLevel hr' ψ) ^ 2 := by
        simp only [n₁', n₁, Real.sq_sqrt (sum_nonneg fun _ _ ↦ hN₁ _ _)]
        exact sum_comm
      have e2 : ∑ θ, n₂' θ ^ 2 = ∑ ψ, n₂ (γ * changeLevel hr' ψ) ^ 2 := by
        simp only [n₂', n₂, Real.sq_sqrt (sum_nonneg fun _ _ ↦ hN₂ _ _)]
        exact sum_comm
      rw [e1, e2]
    · intro γk v₁ v₂ hv₁ hv₂
      have := hH r' hr k' hk γ γk w₁ w₂ v₁ v₂ hw₁ hw₂ hv₁ hv₂
      have e1 : ∑ φ, n₁' (γk * changeLevel hk' φ) ^ 2 = ∑ φ, ∑ ψ,
          N₁ (γ * changeLevel hr' ψ) (γk * changeLevel hk' φ) := by
        simp only [n₁', Real.sq_sqrt (sum_nonneg fun _ _ ↦ hN₁ _ _)]
      have e2 : ∑ φ, n₂' (γk * changeLevel hk' φ) ^ 2 = ∑ φ, ∑ ψ,
          N₂ (γ * changeLevel hr' ψ) (γk * changeLevel hk' φ) := by
        simp only [n₂', Real.sq_sqrt (sum_nonneg fun _ _ ↦ hN₂ _ _)]
      rw [e1, e2]
      exact this

end Young.Hybrid
