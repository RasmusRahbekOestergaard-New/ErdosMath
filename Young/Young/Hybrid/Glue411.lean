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

theorem pairAvgX_sum {r' : ℕ} [NeZero r'] {α : Type*} (t : Finset α)
    (H : α → DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' → ℂ) :
    pairAvgX (fun γ ψ₁ ψ₂ ↦ ∑ i ∈ t, H i γ ψ₁ ψ₂) = ∑ i ∈ t, pairAvgX (H i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [pairAvgX]
  | insert a t ha ih =>
    simp only [sum_insert ha]
    rw [← ih]
    unfold pairAvgX
    simp only [mul_add, sum_add_distrib]

theorem pairAvgX_const_mul {r' : ℕ} [NeZero r'] (c : ℂ)
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' → ℂ) :
    pairAvgX (fun γ ψ₁ ψ₂ ↦ c * H γ ψ₁ ψ₂) = c * pairAvgX H := by
  unfold pairAvgX
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun γ _ ↦ sum_congr rfl fun u _ ↦ sum_congr rfl fun ψ₁ _ ↦
    sum_congr rfl fun ψ₂ _ ↦ by ring

end linear

/-- **The bound for one outer tuple**, for a kernel `H(ν₁, θ₁, ν₂, θ₂)` (the sum over the inner
data already carried out). For each `(r', k')`, `H` may be replaced by a configuration kernel
`G(γ, ψ₁, ψ₂, γ_k, φ₁, φ₂)` that agrees with it when `ψ̄₁ψ₂` and `φ̄₁φ₂` are primitive. -/
theorem config_bound {R k : ℕ} [NeZero R] [NeZero k]
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ k → DirichletCharacter ℂ R →
      DirichletCharacter ℂ k → ℂ)
    (N₁ N₂ : DirichletCharacter ℂ R → DirichletCharacter ℂ k → ℝ) (hN₁ : ∀ ν θ, 0 ≤ N₁ ν θ)
    (hN₂ : ∀ ν θ, 0 ≤ N₂ ν θ) (Bc : ℕ → ℕ → ℝ)
    (hB0 : ∀ r' ∈ R.divisors, ∀ k' ∈ k.divisors, 0 ≤ Bc r' k')
    (hH : ∀ r' (hr : r' ∈ R.divisors) k' (hk : k' ∈ k.divisors),
      haveI : NeZero r' := ⟨(Nat.pos_of_mem_divisors hr).ne'⟩
      haveI : NeZero k' := ⟨(Nat.pos_of_mem_divisors hk).ne'⟩
      ∃ G : DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' →
          DirichletCharacter ℂ k → DirichletCharacter ℂ k' → DirichletCharacter ℂ k' → ℂ,
        (∀ γ ψ₁ ψ₂ γk φ₁ φ₂, (ψ₁⁻¹ * ψ₂).IsPrimitive → (φ₁⁻¹ * φ₂).IsPrimitive →
          H (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ₁)
            (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ₁)
            (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ₂)
            (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ₂) = G γ ψ₁ ψ₂ γk φ₁ φ₂) ∧
      ∀ (γ : DirichletCharacter ℂ R) (γk : DirichletCharacter ℂ k)
        (w₁ w₂ : DirichletCharacter ℂ r' → ℂ) (v₁ v₂ : DirichletCharacter ℂ k' → ℂ),
        (∀ ψ, ‖w₁ ψ‖ ≤ 1) → (∀ ψ, ‖w₂ ψ‖ ≤ 1) → (∀ φ, ‖v₁ φ‖ ≤ 1) → (∀ φ, ‖v₂ φ‖ ≤ 1) →
        ‖∑ φ₁, ∑ φ₂, conj (v₁ φ₁) * v₂ φ₂ * ∑ ψ₁, ∑ ψ₂, conj (w₁ ψ₁) * w₂ ψ₂ *
          G γ ψ₁ ψ₂ γk φ₁ φ₂‖ ≤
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
  haveI : NeZero r' := ⟨(Nat.pos_of_mem_divisors hr).ne'⟩
  haveI : NeZero k' := ⟨(Nat.pos_of_mem_divisors hk).ne'⟩
  have hB := hB0 r' hr k' hk
  obtain ⟨G, hG, hGb⟩ := hH r' hr k' hk
  have hτr : (∑ u : (ZMod r')ˣ, ‖cPrim r' u‖) ≤ (#r'.divisors : ℝ) := sum_norm_cPrim_le r'
  have hτk : (∑ u : (ZMod k')ˣ, ‖cPrim k' u‖) ≤ (#k'.divisors : ℝ) := sum_norm_cPrim_le k'
  have hCk : 0 ≤ ∑ u : (ZMod k')ˣ, ‖cPrim k' u‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hCr : 0 ≤ ∑ u : (ZMod r')ˣ, ‖cPrim r' u‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  -- rewrite through the configuration kernel
  have e : pairAvgD R (fun ν₁ ν₂ ↦ pairAvgD k (fun θ₁ θ₂ ↦ H ν₁ θ₁ ν₂ θ₂) k' hk) r' hr =
      pairAvgX (fun γ ψ₁ ψ₂ ↦ pairAvgX (fun γk φ₁ φ₂ ↦ G γ ψ₁ ψ₂ γk φ₁ φ₂)) := by
    simp only [pairAvgD, pairAvg_eq_X]
    refine pairAvgX_congr fun γ ψ₁ ψ₂ hψ ↦ pairAvgX_congr fun γk φ₁ φ₂ hφ ↦ ?_
    exact hG γ ψ₁ ψ₂ γk φ₁ φ₂ hψ hφ
  rw [e]
  set n₁ : DirichletCharacter ℂ R → ℝ := fun ν ↦ Real.sqrt (∑ θ, N₁ ν θ)
  set n₂ : DirichletCharacter ℂ R → ℝ := fun ν ↦ Real.sqrt (∑ θ, N₂ ν θ)
  have outer := norm_pairAvgX_le hr' (fun γ ψ₁ ψ₂ ↦ pairAvgX (fun γk φ₁ φ₂ ↦ G γ ψ₁ ψ₂ γk φ₁ φ₂))
    n₁ n₂ (B := (∑ u : (ZMod k')ˣ, ‖cPrim k' u‖) * Bc r' k') (by positivity) ?_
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
    have tw : ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r',
        conj (w₁ ψ₁) * w₂ ψ₂ * pairAvgX (fun γk φ₁ φ₂ ↦ G γ ψ₁ ψ₂ γk φ₁ φ₂) =
        pairAvgX (fun γk φ₁ φ₂ ↦ ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r',
          conj (w₁ ψ₁) * w₂ ψ₂ * G γ ψ₁ ψ₂ γk φ₁ φ₂) := by
      rw [pairAvgX_sum]
      refine sum_congr rfl fun ψ₁ _ ↦ ?_
      rw [pairAvgX_sum]
      refine sum_congr rfl fun ψ₂ _ ↦ ?_
      rw [pairAvgX_const_mul]
    rw [tw]
    set n₁' : DirichletCharacter ℂ k → ℝ := fun θ ↦
      Real.sqrt (∑ ψ, N₁ (γ * changeLevel hr' ψ) θ)
    set n₂' : DirichletCharacter ℂ k → ℝ := fun θ ↦
      Real.sqrt (∑ ψ, N₂ (γ * changeLevel hr' ψ) θ)
    have inner := norm_pairAvgX_le hk' (fun γk φ₁ φ₂ ↦ ∑ ψ₁ : DirichletCharacter ℂ r',
      ∑ ψ₂ : DirichletCharacter ℂ r', conj (w₁ ψ₁) * w₂ ψ₂ * G γ ψ₁ ψ₂ γk φ₁ φ₂) n₁' n₂' hB ?_
    · refine inner.trans (le_of_eq ?_)
      have e1 : ∑ θ, n₁' θ ^ 2 = ∑ ψ, n₁ (γ * changeLevel hr' ψ) ^ 2 := by
        simp only [n₁', n₁, Real.sq_sqrt (sum_nonneg fun _ _ ↦ hN₁ _ _)]
        exact sum_comm
      have e2 : ∑ θ, n₂' θ ^ 2 = ∑ ψ, n₂ (γ * changeLevel hr' ψ) ^ 2 := by
        simp only [n₂', n₂, Real.sq_sqrt (sum_nonneg fun _ _ ↦ hN₂ _ _)]
        exact sum_comm
      rw [e1, e2]
    · intro γk v₁ v₂ hv₁ hv₂
      have := hGb γ γk w₁ w₂ v₁ v₂ hw₁ hw₂ hv₁ hv₂
      have e1 : ∑ φ, n₁' (γk * changeLevel hk' φ) ^ 2 = ∑ φ, ∑ ψ,
          N₁ (γ * changeLevel hr' ψ) (γk * changeLevel hk' φ) := by
        simp only [n₁', Real.sq_sqrt (sum_nonneg fun _ _ ↦ hN₁ _ _)]
      have e2 : ∑ φ, n₂' (γk * changeLevel hk' φ) ^ 2 = ∑ φ, ∑ ψ,
          N₂ (γ * changeLevel hr' ψ) (γk * changeLevel hk' φ) := by
        simp only [n₂', Real.sq_sqrt (sum_nonneg fun _ _ ↦ hN₂ _ _)]
      rw [e1, e2]
      exact this

section pairs

variable {k : ℕ}

theorem pull2 {M δ ρ κ : Type*} [AddCommMonoid M] (D : Finset δ) (Rs : Finset ρ) (Ks : Finset κ)
    (f : δ → ρ → κ → M) :
    ∑ d ∈ D, ∑ r ∈ Rs, ∑ k ∈ Ks, f d r k = ∑ r ∈ Rs, ∑ k ∈ Ks, ∑ d ∈ D, f d r k :=
  sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_comm)

/-- The admissible inner pairs `(a, b)` of an outer tuple. -/
noncomputable def validSet (Qs : Finset ℕ) (o : ℕ × ℕ × ℕ × ℕ × ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Icc 1 (Qs.sup id) ×ˢ Icc 1 (Qs.sup id)).filter (validInner Qs Qs o)

/-- The kernel of an outer tuple, the inner data summed. -/
noncomputable def cfgH (Qs : Finset ℕ) (o : ℕ × ℕ × ℕ × ℕ × ℕ)
    (F : (q₁ : ℕ) → DirichletCharacter ℂ q₁ → DirichletCharacter ℂ k →
      (q₂ : ℕ) → DirichletCharacter ℂ q₂ → DirichletCharacter ℂ k → ℂ)
    (ν₁ : DirichletCharacter ℂ o.2.2.2.2) (θ₁ : DirichletCharacter ℂ k)
    (ν₂ : DirichletCharacter ℂ o.2.2.2.2) (θ₂ : DirichletCharacter ℂ k) : ℂ :=
  ∑ x ∈ validSet Qs o, ∑ χ₁' : DirichletCharacter ℂ x.1,
    ∑ ζ₁ : DirichletCharacter ℂ (o.1 * o.2.1), ∑ χ₂' : DirichletCharacter ℂ x.2,
      ∑ ζ₂ : DirichletCharacter ℂ (o.2.2.1 * o.2.2.2.1),
        F (x.1 * oX₁ o) (prodChar χ₁' (prodChar ζ₁ ν₁)) θ₁
          (x.2 * oX₂ o) (prodChar χ₂' (prodChar ζ₂ ν₂)) θ₂

/-- The side-1 norms of an outer tuple. -/
noncomputable def cfgN₁ (Qs : Finset ℕ) (o : ℕ × ℕ × ℕ × ℕ × ℕ)
    (nrm : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ)
    (ν : DirichletCharacter ℂ o.2.2.2.2) (θ : DirichletCharacter ℂ k) : ℝ :=
  ∑ a ∈ (validSet Qs o).image Prod.fst, ∑ χ₁' : DirichletCharacter ℂ a,
    ∑ ζ₁ : DirichletCharacter ℂ (o.1 * o.2.1),
      nrm (a * oX₁ o) (prodChar χ₁' (prodChar ζ₁ ν)) θ ^ 2

/-- The side-2 norms of an outer tuple. -/
noncomputable def cfgN₂ (Qs : Finset ℕ) (o : ℕ × ℕ × ℕ × ℕ × ℕ)
    (nrm : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ)
    (ν : DirichletCharacter ℂ o.2.2.2.2) (θ : DirichletCharacter ℂ k) : ℝ :=
  ∑ b ∈ (validSet Qs o).image Prod.snd, ∑ χ₂' : DirichletCharacter ℂ b,
    ∑ ζ₂ : DirichletCharacter ℂ (o.2.2.1 * o.2.2.2.1),
      nrm (b * oX₂ o) (prodChar χ₂' (prodChar ζ₂ ν)) θ ^ 2

theorem cfgN₁_nonneg (Qs : Finset ℕ) (o : ℕ × ℕ × ℕ × ℕ × ℕ)
    (nrm : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ) (ν θ) :
    0 ≤ cfgN₁ Qs o nrm ν θ :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem cfgN₂_nonneg (Qs : Finset ℕ) (o : ℕ × ℕ × ℕ × ℕ × ℕ)
    (nrm : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ) (ν θ) :
    0 ≤ cfgN₂ Qs o nrm ν θ :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The twisted bilinear bound asked of the configurations of an outer tuple: for each `(r', k')`
a configuration kernel agreeing with `cfgH` on the primitive pairs, with its twisted bilinear forms
bounded by `Bc r' k'`. -/
def CfgBound (Qs : Finset ℕ) (o : ℕ × ℕ × ℕ × ℕ × ℕ)
    (F : (q₁ : ℕ) → DirichletCharacter ℂ q₁ → DirichletCharacter ℂ k →
      (q₂ : ℕ) → DirichletCharacter ℂ q₂ → DirichletCharacter ℂ k → ℂ)
    (nrm : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ)
    (Bc : ℕ → ℕ → ℝ) : Prop :=
  ∀ r' (hr : r' ∈ o.2.2.2.2.divisors) k' (hk : k' ∈ k.divisors),
    haveI : NeZero r' := ⟨(Nat.pos_of_mem_divisors hr).ne'⟩
    haveI : NeZero k' := ⟨(Nat.pos_of_mem_divisors hk).ne'⟩
    0 ≤ Bc r' k' ∧
    ∃ G : DirichletCharacter ℂ o.2.2.2.2 → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' →
        DirichletCharacter ℂ k → DirichletCharacter ℂ k' → DirichletCharacter ℂ k' → ℂ,
      (∀ γ ψ₁ ψ₂ γk φ₁ φ₂, (ψ₁⁻¹ * ψ₂).IsPrimitive → (φ₁⁻¹ * φ₂).IsPrimitive →
        cfgH Qs o F (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ₁)
          (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ₁)
          (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ₂)
          (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ₂) = G γ ψ₁ ψ₂ γk φ₁ φ₂) ∧
    ∀ (γ : DirichletCharacter ℂ o.2.2.2.2) (γk : DirichletCharacter ℂ k)
      (w₁ w₂ : DirichletCharacter ℂ r' → ℂ) (v₁ v₂ : DirichletCharacter ℂ k' → ℂ),
      (∀ ψ, ‖w₁ ψ‖ ≤ 1) → (∀ ψ, ‖w₂ ψ‖ ≤ 1) → (∀ φ, ‖v₁ φ‖ ≤ 1) → (∀ φ, ‖v₂ φ‖ ≤ 1) →
      ‖∑ φ₁, ∑ φ₂, conj (v₁ φ₁) * v₂ φ₂ * ∑ ψ₁, ∑ ψ₂, conj (w₁ ψ₁) * w₂ ψ₂ *
        G γ ψ₁ ψ₂ γk φ₁ φ₂‖ ≤
      Bc r' k' *
        Real.sqrt (∑ φ, ∑ ψ, cfgN₁ Qs o nrm (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ)
          (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ)) *
        Real.sqrt (∑ φ, ∑ ψ, cfgN₂ Qs o nrm (γ * changeLevel (Nat.dvd_of_mem_divisors hr) ψ)
          (γk * changeLevel (Nat.dvd_of_mem_divisors hk) φ))

open scoped Classical in
/-- **All pairs, by outer tuples.** -/
theorem pairs_bound (hk : k ≠ 0) (Qs : Finset ℕ) (h0 : 0 ∉ Qs)
    (F : (q₁ : ℕ) → DirichletCharacter ℂ q₁ → DirichletCharacter ℂ k →
      (q₂ : ℕ) → DirichletCharacter ℂ q₂ → DirichletCharacter ℂ k → ℂ)
    (nrm : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ)
    (Bc : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ → ℝ)
    (hB : ∀ o ∈ (Qs ×ˢ Qs).image (fun x ↦ outer x.1 x.2), CfgBound Qs o F nrm (Bc o)) :
    ‖∑ q₁ ∈ Qs, ∑ χ₁ : DirichletCharacter ℂ q₁, ∑ θ₁ : DirichletCharacter ℂ k,
      ∑ q₂ ∈ Qs, ∑ χ₂ : DirichletCharacter ℂ q₂, ∑ θ₂ : DirichletCharacter ℂ k,
        F q₁ χ₁ θ₁ q₂ χ₂ θ₂‖ ≤
      ∑ o ∈ (Qs ×ˢ Qs).image (fun x ↦ outer x.1 x.2), ∑ r' ∈ o.2.2.2.2.divisors,
        ∑ k' ∈ k.divisors, (#r'.divisors : ℝ) * (#k'.divisors : ℝ) * Bc o r' k' *
          Real.sqrt (∑ ν, ∑ θ, cfgN₁ Qs o nrm ν θ) * Real.sqrt (∑ ν, ∑ θ, cfgN₂ Qs o nrm ν θ) := by
  haveI : NeZero k := ⟨hk⟩
  rw [sum_pairs_lemma411 k hk Qs h0 F]
  refine (norm_sum_le _ _).trans (sum_le_sum fun o ho ↦ ?_)
  obtain ⟨⟨q₁, q₂⟩, hq, rfl⟩ := mem_image.1 ho
  haveI : NeZero (outer q₁ q₂).2.2.2.2 := ⟨qR_ne_zero q₁ q₂⟩
  -- move the inner sums inside the averages
  have e : (∑ x ∈ (Icc 1 (Qs.sup id) ×ˢ Icc 1 (Qs.sup id)).filter (validInner Qs Qs (outer q₁ q₂)),
      ∑ χ₁' : DirichletCharacter ℂ x.1,
        ∑ ζ₁ : DirichletCharacter ℂ ((outer q₁ q₂).1 * (outer q₁ q₂).2.1),
          ∑ χ₂' : DirichletCharacter ℂ x.2,
            ∑ ζ₂ : DirichletCharacter ℂ ((outer q₁ q₂).2.2.1 * (outer q₁ q₂).2.2.2.1),
              ∑ r' ∈ (outer q₁ q₂).2.2.2.2.divisors.attach,
                pairAvgD (outer q₁ q₂).2.2.2.2 (fun ν₁ ν₂ ↦
                  ∑ k' ∈ k.divisors.attach, pairAvgD k (fun θ₁ θ₂ ↦
                    F (x.1 * oX₁ (outer q₁ q₂)) (prodChar χ₁' (prodChar ζ₁ ν₁)) θ₁
                      (x.2 * oX₂ (outer q₁ q₂)) (prodChar χ₂' (prodChar ζ₂ ν₂)) θ₂) k' k'.2)
                  r' r'.2) =
      ∑ r' ∈ (outer q₁ q₂).2.2.2.2.divisors.attach, pairAvgD (outer q₁ q₂).2.2.2.2
        (fun ν₁ ν₂ ↦ ∑ k' ∈ k.divisors.attach, pairAvgD k
          (fun θ₁ θ₂ ↦ cfgH Qs (outer q₁ q₂) F ν₁ θ₁ ν₂ θ₂) k' k'.2) r' r'.2 := by
    unfold cfgH validSet
    simp only [pairAvgD_sum]
    refine (sum_congr rfl fun x _ ↦ sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦
      sum_congr rfl fun c _ ↦ pull2 _ _ _ _).trans ?_
    refine (sum_congr rfl fun x _ ↦ sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦
      pull2 _ _ _ _).trans ?_
    refine (sum_congr rfl fun x _ ↦ sum_congr rfl fun a _ ↦ pull2 _ _ _ _).trans ?_
    refine (sum_congr rfl fun x _ ↦ pull2 _ _ _ _).trans ?_
    exact pull2 _ _ _ _
  rw [e]
  have hB' := hB _ ho
  refine (config_bound (cfgH Qs (outer q₁ q₂) F) (cfgN₁ Qs (outer q₁ q₂) nrm)
    (cfgN₂ Qs (outer q₁ q₂) nrm) (cfgN₁_nonneg _ _ _) (cfgN₂_nonneg _ _ _) (Bc (outer q₁ q₂))
    (fun r' hr k' hk ↦ (hB' r' hr k' hk).1) fun r' hr k' hk ↦ (hB' r' hr k' hk).2).trans ?_
  exact le_rfl

end pairs

end Young.Hybrid
