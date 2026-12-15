/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Reduction

/-!
# Young's norm `Δ₂` (5.8)

`Δ₂(Q, k, T, N)` sums over all `Q/2 < q ≤ Q` (no condition `(q, k) = 1`) and the primitive
characters `ψ` mod `qk`:

`Δ₂ = max_{‖α‖ = 1} ∫_{T/2 ≤ |t| ≤ T} ∑_{Q/2 < q ≤ Q} ∑*_{ψ mod qk} |∑ α_{a,b} ψ(a) \bar ψ(b) (a/b)^{it}|² dt`.

For `(q, k) = 1` the map `(χ, θ) ↦ χθ` sends pairs of primitive characters mod `q` and mod `k`
injectively to primitive characters mod `qk`, so `Δ_prim ≤ Δ₂` (`youngBound_prim_of_two`).
With `Reduction.lean`, Theorem 1.6 for `Δ₂` is what Young's Section 5 proves.
-/

open Finset MeasureTheory

namespace Young.Hybrid

/-- The moduli `Q/2 < q ≤ Q`, with no coprimality condition. -/
noncomputable def moduliAll (Q : ℝ) : Finset ℕ :=
  (Icc 1 ⌊Q⌋₊).filter fun q ↦ Q / 2 < (q : ℝ)

/-- `λ_{ψ,t}(a, b) = ψ(a) \bar{ψ(b)} (a/b)^{it}` for a single character `ψ`. -/
noncomputable def lam1 {m : ℕ} (ψ : DirichletCharacter ℂ m) (t : ℝ) (p : ℕ × ℕ) : ℂ :=
  ψ p.1 * (starRingEnd ℂ) (ψ p.2) *
    Complex.exp ((t * (Real.log p.1 - Real.log p.2) : ℝ) * Complex.I)

theorem continuous_lam1 {m : ℕ} (ψ : DirichletCharacter ℂ m) (p : ℕ × ℕ) :
    Continuous fun t ↦ lam1 ψ t p := by
  unfold lam1; fun_prop

open scoped Classical in
/-- The integrand of Young's `Δ₂` (5.8). -/
noncomputable def famG2 (Q : ℝ) (k : ℕ) (N : ℝ) (α : ℕ × ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ q ∈ moduliAll Q, ∑ ψ : DirichletCharacter ℂ (q * k) with ψ.IsPrimitive,
    ‖∑ p ∈ pairs N, α p * lam1 ψ t p‖ ^ 2

/-- Young's quadratic form `Δ₂` (5.8). -/
noncomputable def youngSum2 (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) : ℝ :=
  ∫ t in dyadic T, famG2 Q k N α t

/-- `Δ₂(Q, k, T, N) ≤ D`. -/
def YoungBound2 (Q : ℝ) (k : ℕ) (T N D : ℝ) : Prop :=
  ∀ α : ℕ × ℕ → ℂ, youngSum2 Q k T N α ≤ D * ∑ p ∈ pairs N, ‖α p‖ ^ 2

theorem continuous_famG2 (Q : ℝ) (k : ℕ) (N : ℝ) (α : ℕ × ℕ → ℂ) :
    Continuous (famG2 Q k N α) := by
  unfold famG2
  exact continuous_finsetSum _ fun q _ ↦ continuous_finsetSum _ fun ψ _ ↦
    ((continuous_finsetSum _ fun p _ ↦ continuous_const.mul (continuous_lam1 ψ p)).norm.pow 2)

theorem lam_eq_lam1_prodChar {q k : ℕ} (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k)
    (t : ℝ) (p : ℕ × ℕ) : lam χ θ t p = lam1 (prodChar χ θ) t p := by
  unfold lam lam1
  rw [prodChar_apply, prodChar_apply]

/-- `(χ, θ) ↦ χθ` is injective for coprime levels. -/
theorem prodChar_injective {q k : ℕ} [NeZero q] [NeZero k] (hqk : Nat.Coprime q k)
    {χ χ' : DirichletCharacter ℂ q} {θ θ' : DirichletCharacter ℂ k}
    (h : prodChar χ θ = prodChar χ' θ') : χ = χ' ∧ θ = θ' := by
  have hn : ∀ n : ℕ, χ n * θ n = χ' n * θ' n := fun n ↦ by
    rw [← prodChar_apply, ← prodChar_apply, h]
  exact ⟨eq_left_of_mul_eq hqk hn,
    eq_left_of_mul_eq hqk.symm fun n ↦ by rw [mul_comm, hn n, mul_comm]⟩

theorem moduli_subset_moduliAll (Q : ℝ) (k : ℕ) : moduli Q k ⊆ moduliAll Q := by
  intro q hq
  unfold moduli at hq
  unfold moduliAll
  rw [mem_filter] at hq ⊢
  exact ⟨hq.1, hq.2.1⟩

open scoped Classical in
theorem famG_prim_le_famG2 {Q N : ℝ} {k : ℕ} (hk : 1 ≤ k) (α : ℕ × ℕ → ℂ) (t : ℝ) :
    famG primΘ Q k N α t ≤ famG2 Q k N α t := by
  have : NeZero k := ⟨by omega⟩
  unfold famG famG2
  refine (sum_le_sum fun q hq ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (moduli_subset_moduliAll Q k) fun q _ _ ↦ by positivity)
  obtain ⟨hq1, -, -, hqk⟩ := mem_moduli hq
  have : NeZero q := ⟨by omega⟩
  obtain ⟨G, hG⟩ : ∃ G : DirichletCharacter ℂ (q * k) → ℝ,
      G = fun ψ ↦ ‖∑ p ∈ pairs N, α p * lam1 ψ t p‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset (DirichletCharacter ℂ q),
      A = (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset (DirichletCharacter ℂ k),
      B = (univ : Finset (DirichletCharacter ℂ k)).filter (·.IsPrimitive) := ⟨_, rfl⟩
  have hG0 : ∀ ψ, 0 ≤ G ψ := fun ψ ↦ by rw [hG]; positivity
  rw [← hA]
  have hR : ∑ ψ : DirichletCharacter ℂ (q * k) with ψ.IsPrimitive,
      ‖∑ p ∈ pairs N, α p * lam1 ψ t p‖ ^ 2 =
      ∑ ψ : DirichletCharacter ℂ (q * k) with ψ.IsPrimitive, G ψ := by rw [hG]
  rw [hR]
  have hinj : Set.InjOn (fun y : DirichletCharacter ℂ q × DirichletCharacter ℂ k ↦
      prodChar y.1 y.2) ((A ×ˢ B : Finset _) : Set _) := by
    intro y _ y' _ h
    obtain ⟨h1, h2⟩ := prodChar_injective hqk h
    exact Prod.ext h1 h2
  calc ∑ χ ∈ A, ∑ θ : DirichletCharacter ℂ k, ‖∑ p ∈ pairs N, α p * lamΘ primΘ χ θ t p‖ ^ 2
      = ∑ χ ∈ A, ∑ θ ∈ B, G (prodChar χ θ) := by
        refine sum_congr rfl fun χ _ ↦ ?_
        rw [hB, sum_filter]
        refine sum_congr rfl fun θ _ ↦ ?_
        unfold lamΘ primΘ
        split_ifs with h
        · rw [hG]; simp only [lam_eq_lam1_prodChar]
        · simp
    _ = ∑ y ∈ A ×ˢ B, G (prodChar y.1 y.2) :=
        (sum_product (f := fun y : DirichletCharacter ℂ q × DirichletCharacter ℂ k ↦
          G (prodChar y.1 y.2)) A B).symm
    _ = ∑ ψ ∈ (A ×ˢ B).image (fun y ↦ prodChar y.1 y.2), G ψ := (sum_image hinj).symm
    _ ≤ ∑ ψ : DirichletCharacter ℂ (q * k) with ψ.IsPrimitive, G ψ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun ψ _ _ ↦ hG0 ψ
        intro ψ hψ
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hψ
        rw [mem_product, hA, hB] at hy
        exact mem_filter.2 ⟨mem_univ _,
          isPrimitive_prodChar hqk (mem_filter.1 hy.1).2 (mem_filter.1 hy.2).2⟩

/-- **`Δ_prim ≤ Δ₂`.** -/
theorem youngBound_prim_of_two {Q T N D : ℝ} {k : ℕ} (hk : 1 ≤ k) (h : YoungBound2 Q k T N D) :
    YoungBound primΘ Q k T N D := by
  intro α
  refine le_trans ?_ (h α)
  rw [youngSum_eq_famG]
  exact integral_mono (integrableOn_dyadic (continuous_famG _ _ _ _) T)
    (integrableOn_dyadic (continuous_famG2 _ _ _ _) T) fun t ↦ famG_prim_le_famG2 hk α t

end Young.Hybrid
