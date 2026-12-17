/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Duality
import Young.Hybrid.BilCalc

/-!
# The side large sieve from Young's norm (Theorem 1.5, stage E2)

`sideSieve_of_dualBound`: the dual form of `Δ(R, ℓ, U, N) ≤ D` (`DualBound`) is a `SideSieve` for
the family `(q, χ, θ)` (`famSet`) with kernel `λ_{χθ, t - c₀}` and coefficients supported in
`c₀ + dyadic U`. `SideSieve.comp` moves a side sieve along an injective map of indices, and
`SideSieve.mono` passes to fewer dual points.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {ι ι' : Type*}

/-- The family `(q, χ, θ)`, `q ∈ Qs`, `χ` primitive mod `q`, `θ` mod `ℓ`, as a finset. -/
noncomputable def famSet (Qs : Finset ℕ) (ℓ : ℕ) :
    Finset (Σ q : ℕ, DirichletCharacter ℂ q × DirichletCharacter ℂ ℓ) := by
  classical
  exact Qs.sigma fun q ↦ (univ.filter fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive) ×ˢ univ

theorem fam_eq_sum_famSet {M : Type*} [AddCommMonoid M] (Qs : Finset ℕ) (ℓ : ℕ)
    (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ ℓ → M) :
    fam Qs ℓ f = ∑ x ∈ famSet Qs ℓ, f x.1 x.2.1 x.2.2 := by
  classical
  unfold fam famSet
  rw [sum_sigma]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [sum_product]

/-- The shifted Young kernel. -/
noncomputable def lamShift (ℓ : ℕ) (c₀ : ℝ) :
    (Σ q : ℕ, DirichletCharacter ℂ q × DirichletCharacter ℂ ℓ) → ℝ → ℕ × ℕ → ℂ :=
  fun x t p ↦ lam x.2.1 x.2.2 (t - c₀) p

theorem continuous_lamShift (ℓ : ℕ) (c₀ : ℝ) (x : Σ q : ℕ, DirichletCharacter ℂ q ×
    DirichletCharacter ℂ ℓ) (p : ℕ × ℕ) : Continuous fun t ↦ lamShift ℓ c₀ x t p := by
  have := continuous_lamΘ allΘ x.2.1 x.2.2 p
  have e : ∀ t, lamΘ allΘ x.2.1 x.2.2 t p = lam x.2.1 x.2.2 t p := fun t ↦ by
    simp [lamΘ, allΘ]
  simp only [e] at this
  exact this.comp (continuous_id.sub continuous_const)

/-- **The side large sieve for Young's family.** -/
theorem sideSieve_of_dualBound {Qs : Finset ℕ} {ℓ : ℕ} {U N D : ℝ}
    (hD : DualBound Qs ℓ U N (lamK allΘ ℓ) D) (c₀ : ℝ) {P : Finset (ℕ × ℕ)} (hP : P ⊆ pairs N) :
    SideSieve (famSet Qs ℓ) {t | t - c₀ ∈ dyadic U} (lamShift ℓ c₀) P D := by
  intro β hβ
  set β' : Coef ℓ := fun q χ θ t ↦ β ⟨q, (χ, θ)⟩ (t + c₀)
  have hβ' : ∀ q χ θ, Continuous (β' q χ θ) := fun q χ θ ↦
    (hβ.1 ⟨q, (χ, θ)⟩).1.comp (continuous_id.add continuous_const)
  have hvan : ∀ x t, t ∉ dyadic U → β x (t + c₀) = 0 := fun x t ht ↦
    hβ.2 x _ (by simpa using ht)
  -- the dual vector is the side sum
  have hvec : ∀ p, dualVec Qs ℓ U (lamK allΘ ℓ) β' p = sideSum (famSet Qs ℓ) β (lamShift ℓ c₀) p := by
    intro p
    unfold dualVec sideSum
    rw [fam_eq_sum_famSet]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      simp only [β']; rw [hvan x t ht, zero_mul]]
    have := integral_add_right_eq_self (μ := volume) (fun t ↦ β x t * lamShift ℓ c₀ x t p) c₀
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [β', lamK, lamShift, lamΘ, add_sub_cancel_right]
    rw [if_pos (show allΘ ℓ x.snd.2 from trivial)]
  have hnorm : betaNormSq Qs ℓ U β' = bnrm (famSet Qs ℓ) β ^ 2 := by
    unfold betaNormSq
    rw [fam_eq_sum_famSet, bnrm_sq]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      simp only [β']; rw [hvan x t ht, norm_zero]; norm_num]
    exact integral_add_right_eq_self (μ := volume) (fun t ↦ ‖β x t‖ ^ 2) c₀
  have h := hD β' hβ'
  rw [hnorm] at h
  refine le_trans ?_ h
  calc ∑ p ∈ P, ‖sideSum (famSet Qs ℓ) β (lamShift ℓ c₀) p‖ ^ 2
      = ∑ p ∈ P, ‖dualVec Qs ℓ U (lamK allΘ ℓ) β' p‖ ^ 2 := by simp only [hvec]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hP fun _ _ _ ↦ sq_nonneg _

/-- **Moving a side sieve along an injective map of indices.** -/
theorem SideSieve.comp {κ : Type*} [DecidableEq ι] {J : Finset ι} {S : Set ℝ}
    {Λ : ι → ℝ → κ → ℂ} {P : Finset κ} {D : ℝ} (h : SideSieve J S Λ P D)
    (hΛ : ∀ i c, Continuous fun t ↦ Λ i t c) (J' : Finset ι')
    (φ : ι' → ι) (hφ : Set.InjOn φ J') (hJ : ∀ j ∈ J', φ j ∈ J) :
    SideSieve J' S (fun j t c ↦ Λ (φ j) t c) P D := by
  intro β hβ
  set β₀ : ι → ℝ → ℂ := fun i t ↦ ∑ j ∈ J', if φ j = i then β j t else 0
  have hβ₀ : BetaIn S β₀ := by
    refine ⟨fun i ↦ ⟨continuous_finsetSum _ fun j _ ↦ ?_, ?_⟩, fun i t ht ↦ ?_⟩
    · split_ifs
      · exact (hβ.1 j).1
      · exact continuous_const
    · refine HasCompactSupport.intro (J'.isCompact_biUnion fun j _ ↦ (hβ.1 j).2) fun t ht ↦ ?_
      simp only [Set.mem_iUnion, not_exists] at ht
      exact sum_eq_zero fun j hj ↦ by
        split_ifs
        · exact image_eq_zero_of_notMem_tsupport (ht j hj)
        · rfl
    · exact sum_eq_zero fun j _ ↦ by split_ifs <;> simp [hβ.2 j t ht]
  have hfil : ∀ i, β₀ i = fun t ↦ ∑ j ∈ J'.filter (fun j ↦ φ j = i), β j t := fun i ↦ by
    funext t; simp only [β₀]; rw [sum_filter]
  have hcard : ∀ i, (J'.filter (fun j ↦ φ j = i)).card ≤ 1 := fun i ↦ by
    rw [card_le_one]
    intro a ha b hb
    rw [mem_filter] at ha hb
    exact hφ ha.1 hb.1 (ha.2.trans hb.2.symm)
  have hsq : ∀ (s : Finset ι') (f : ι' → ℂ), s.card ≤ 1 → ‖∑ j ∈ s, f j‖ ^ 2 = ∑ j ∈ s, ‖f j‖ ^ 2 := by
    intro s f hs
    rcases s.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · simp [h]
    · have : s = {a} := eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb ↦ card_le_one.1 hs b hb a ha⟩
      simp [this]
  have hside : ∀ c, sideSum J β₀ Λ c = sideSum J' β (fun j t c ↦ Λ (φ j) t c) c := by
    intro c
    unfold sideSum
    have e : ∀ i ∈ J, ∫ t, β₀ i t * Λ i t c =
        ∑ j ∈ J'.filter (fun j ↦ φ j = i), ∫ t, β j t * Λ (φ j) t c := by
      intro i _
      rw [hfil i, ← integral_finsetSum]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        simp only [sum_mul]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [(mem_filter.1 hj).2]
      · intro j hj
        rw [(mem_filter.1 hj).2]
        exact ((hβ.1 j).1.mul (hΛ i c)).integrable_of_hasCompactSupport (hβ.1 j).2.mul_right
    rw [sum_congr rfl e]
    exact sum_fiberwise_of_maps_to hJ _
  have hn : bnrm J β₀ ^ 2 = bnrm J' β ^ 2 := by
    rw [bnrm_sq, bnrm_sq]
    have e : ∀ i ∈ J, ∫ t, ‖β₀ i t‖ ^ 2 = ∑ j ∈ J'.filter (fun j ↦ φ j = i), ∫ t, ‖β j t‖ ^ 2 := by
      intro i _
      rw [hfil i]
      simp only
      simp_rw [hsq _ _ (hcard i)]
      exact integral_finsetSum _ fun j _ ↦ hβ.1.integrable_sq j
    rw [sum_congr rfl e]
    exact sum_fiberwise_of_maps_to hJ _
  have := h β₀ hβ₀
  simp only [hside] at this
  rwa [hn] at this

theorem SideSieve.mono {κ : Type*} {J : Finset ι} {S S' : Set ℝ} {Λ : ι → ℝ → κ → ℂ}
    {P P' : Finset κ} {D D' : ℝ} (h : SideSieve J S Λ P D) (hS : S' ⊆ S) (hP : P' ⊆ P)
    (hD : D ≤ D') : SideSieve J S' Λ P' D' := by
  intro β hβ
  have := h β ⟨hβ.1, fun j t ht ↦ hβ.2 j t fun h' ↦ ht (hS h')⟩
  calc ∑ c ∈ P', ‖sideSum J β Λ c‖ ^ 2 ≤ ∑ c ∈ P, ‖sideSum J β Λ c‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hP fun _ _ _ ↦ sq_nonneg _
    _ ≤ D * bnrm J β ^ 2 := this
    _ ≤ D' * bnrm J β ^ 2 := mul_le_mul_of_nonneg_right hD (sq_nonneg _)

theorem SideSieve.union {κ : Type*} [DecidableEq κ] {J : Finset ι} {S : Set ℝ}
    {Λ : ι → ℝ → κ → ℂ} {P₁ P₂ : Finset κ} {D₁ D₂ : ℝ} (h₁ : SideSieve J S Λ P₁ D₁)
    (h₂ : SideSieve J S Λ P₂ D₂) : SideSieve J S Λ (P₁ ∪ P₂) (D₁ + D₂) := by
  intro β hβ
  have a := h₁ β hβ
  have b := h₂ β hβ
  calc ∑ c ∈ P₁ ∪ P₂, ‖sideSum J β Λ c‖ ^ 2 ≤
        ∑ c ∈ P₁, ‖sideSum J β Λ c‖ ^ 2 + ∑ c ∈ P₂, ‖sideSum J β Λ c‖ ^ 2 := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ ≤ _ := by linarith

theorem SideSieve.biUnion {κ α : Type*} [DecidableEq κ] {J : Finset ι} {S : Set ℝ}
    {Λ : ι → ℝ → κ → ℂ} (A : Finset α) {P : α → Finset κ} {D : α → ℝ}
    (h : ∀ a ∈ A, SideSieve J S Λ (P a) (D a)) (hD : ∀ a ∈ A, 0 ≤ D a) :
    SideSieve J S Λ (A.biUnion P) (∑ a ∈ A, D a) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro β _
    simp
  | insert a A ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (h a (mem_insert_self a A)).union
      (ih (fun b hb ↦ h b (mem_insert_of_mem hb)) fun b hb ↦ hD b (mem_insert_of_mem hb))

/-- **Changing the dual points along an injective map.** -/
theorem SideSieve.map {κ κ' : Type*} [DecidableEq κ] {J : Finset ι} {S : Set ℝ}
    {Λ : ι → ℝ → κ → ℂ} {P' : Finset κ'} {D : ℝ} (g : κ' → κ) (hg : Set.InjOn g P')
    (h : SideSieve J S Λ (P'.image g) D) : SideSieve J S (fun j t c ↦ Λ j t (g c)) P' D := by
  intro β hβ
  have := h β hβ
  rw [sum_image hg] at this
  exact this

end Young.Hybrid
