/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Props
import Young.Hybrid.Divisor

/-!
# From primitive `θ` to all `θ`

Young's Section 5 proves Theorems 1.5 and 1.6 for the norm `Δ_prim` (his (5.7)), where `θ` runs
over the primitive characters mod `k` only. Every `θ` mod `k` is induced by a unique primitive
`θ*` mod some `j ∣ k`, and `λ_{χθ,t}(a, b) = λ_{χθ*,t}(a, b)` when `(ab, k) = 1` and `0` otherwise.
Hence (`youngBound_all_of_prim`)

`Δ(Q, k, T, N) ≤ ∑_{j ∣ k} Δ_prim(Q, j, T, N)`,

and with the divisor bound every bound `H1(e)`, `H2(e)` for `Δ_prim` transfers to `Δ`
(`h1_all_of_prim`, `h2_all_of_prim`). So Theorems 1.5 and 1.6 for `Δ_prim` give Theorem 1.1
(`theorem11_of_prim`).
-/

open Finset MeasureTheory Real

namespace Young.Hybrid

/-- `ψ` mod `j` lifted to level `k` (and `1` if `j ∤ k`). -/
noncomputable def liftChar (k : ℕ) (x : Σ j : ℕ, DirichletCharacter ℂ j) :
    DirichletCharacter ℂ k :=
  if h : x.1 ∣ k then DirichletCharacter.changeLevel h x.2 else 1

theorem changeLevel_apply_nat {j k : ℕ} (h : j ∣ k) (ψ : DirichletCharacter ℂ j) (n : ℕ) :
    DirichletCharacter.changeLevel h ψ n = if Nat.Coprime n k then ψ n else 0 := by
  split_ifs with hc
  · have hc' : IsCoprime (n : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.2 hc
    have := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := ψ) h hc'
    simpa using this
  · apply MulChar.map_nonunit
    rwa [ZMod.isUnit_iff_coprime]

/-- The coefficients restricted to `(ab, k) = 1`. -/
noncomputable def coprimeCoeff (k : ℕ) (α : ℕ × ℕ → ℂ) (x : ℕ × ℕ) : ℂ := by
  classical
  exact if Nat.Coprime (x.1 * x.2) k then α x else 0

theorem lam_changeLevel {q j k : ℕ} (h : j ∣ k) (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ j) (t : ℝ) (α : ℕ × ℕ → ℂ) (x : ℕ × ℕ) :
    α x * lam χ (DirichletCharacter.changeLevel h ψ) t x = coprimeCoeff k α x * lam χ ψ t x := by
  unfold coprimeCoeff lam
  rw [changeLevel_apply_nat h, changeLevel_apply_nat h]
  by_cases hc : Nat.Coprime (x.1 * x.2) k
  · rw [if_pos hc, if_pos (Nat.coprime_mul_iff_left.1 hc).1, if_pos (Nat.coprime_mul_iff_left.1 hc).2]
  · rw [if_neg hc]
    have : ¬ Nat.Coprime x.1 k ∨ ¬ Nat.Coprime x.2 k := by
      by_contra h'
      push Not at h'
      exact hc (Nat.coprime_mul_iff_left.2 ⟨h'.1, h'.2⟩)
    rcases this with h1 | h1 <;> simp [h1]

open scoped Classical in
/-- Every `θ` mod `k` is a lift of a primitive character mod a divisor of `k`. -/
theorem sum_theta_le {k : ℕ} (hk : k ≠ 0) (G : DirichletCharacter ℂ k → ℝ) (hG : ∀ θ, 0 ≤ G θ) :
    ∑ θ, G θ ≤ ∑ j ∈ k.divisors, ∑ ψ : DirichletCharacter ℂ j with ψ.IsPrimitive,
      G (liftChar k ⟨j, ψ⟩) := by
  classical
  rw [← sum_sigma (f := fun x ↦ G (liftChar k x))]
  set S := k.divisors.sigma fun j ↦
    (univ : Finset (DirichletCharacter ℂ j)).filter (·.IsPrimitive) with hS
  have hmaps : ∀ x ∈ S, liftChar k x ∈ (univ : Finset (DirichletCharacter ℂ k)) :=
    fun _ _ ↦ mem_univ _
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun θ _ ↦ ?_
  have hmem : (⟨θ.conductor, θ.primitiveCharacter⟩ : Σ j, DirichletCharacter ℂ j) ∈
      S.filter (fun x ↦ liftChar k x = θ) := by
    rw [mem_filter, hS, mem_sigma, Nat.mem_divisors, mem_filter]
    refine ⟨⟨⟨θ.conductor_dvd_level, hk⟩, mem_univ _, θ.primitiveCharacter_isPrimitive⟩, ?_⟩
    simp only [liftChar, dif_pos θ.conductor_dvd_level]
    exact θ.changeLevel_primitiveCharacter
  calc G θ = G (liftChar k ⟨_, θ.primitiveCharacter⟩) := by rw [(mem_filter.1 hmem).2]
    _ ≤ ∑ x ∈ S.filter (fun x ↦ liftChar k x = θ), G (liftChar k x) :=
        single_le_sum (f := fun x ↦ G (liftChar k x)) (fun x _ ↦ hG _) hmem

theorem mem_moduli_of_dvd {Q : ℝ} {j k q : ℕ} (h : j ∣ k) (hq : q ∈ moduli Q k) :
    q ∈ moduli Q j := by
  unfold moduli at hq ⊢
  rw [mem_filter] at hq ⊢
  exact ⟨hq.1, hq.2.1, Nat.Coprime.coprime_dvd_right h hq.2.2⟩

open scoped Classical in
theorem famG_all_le {Q N : ℝ} {k : ℕ} (hk : k ≠ 0) (α : ℕ × ℕ → ℂ) (t : ℝ) :
    famG allΘ Q k N α t ≤ ∑ j ∈ k.divisors, famG primΘ Q j N (coprimeCoeff k α) t := by
  unfold famG
  calc _ ≤ ∑ q ∈ moduli Q k, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∑ j ∈ k.divisors,
        ∑ ψ : DirichletCharacter ℂ j,
          ‖∑ x ∈ pairs N, coprimeCoeff k α x * lamΘ primΘ χ ψ t x‖ ^ 2 := by
        refine sum_le_sum fun q _ ↦ sum_le_sum fun χ _ ↦ ?_
        refine (sum_theta_le hk _ fun _ ↦ sq_nonneg _).trans_eq ?_
        refine sum_congr rfl fun j hj ↦ ?_
        rw [sum_filter]
        refine sum_congr rfl fun ψ _ ↦ ?_
        have hjk : j ∣ k := Nat.dvd_of_mem_divisors hj
        split_ifs with hψ
        · simp only [liftChar, dif_pos hjk, lamΘ, allΘ, primΘ, if_true, if_pos hψ,
            lam_changeLevel hjk, hψ]
        · simp [lamΘ, primΘ, hψ]
    _ = ∑ j ∈ k.divisors, ∑ q ∈ moduli Q k, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∑ ψ : DirichletCharacter ℂ j,
          ‖∑ x ∈ pairs N, coprimeCoeff k α x * lamΘ primΘ χ ψ t x‖ ^ 2 := by
        exact (sum_congr rfl fun q _ ↦ sum_comm).trans sum_comm
    _ ≤ _ := by
        refine sum_le_sum fun j hj ↦ ?_
        refine sum_le_sum_of_subset_of_nonneg
          (fun q hq ↦ mem_moduli_of_dvd (Nat.dvd_of_mem_divisors hj) hq) fun q _ _ ↦ ?_
        positivity

theorem youngSum_all_le {Q T N : ℝ} {k : ℕ} (hk : k ≠ 0) (α : ℕ × ℕ → ℂ) :
    youngSum allΘ Q k T N α ≤ ∑ j ∈ k.divisors, youngSum primΘ Q j T N (coprimeCoeff k α) := by
  simp only [youngSum_eq_famG]
  rw [← integral_finsetSum _ fun j _ ↦
    integrableOn_dyadic (continuous_famG (Θ := primΘ) Q j N (coprimeCoeff k α)) T]
  exact integral_mono (integrableOn_dyadic (continuous_famG _ _ _ _) T)
    (integrable_finsetSum _ fun j _ ↦ integrableOn_dyadic (continuous_famG _ _ _ _) T)
    fun t ↦ famG_all_le hk α t

/-- **`Δ(Q, k, T, N) ≤ ∑_{j ∣ k} Δ_prim(Q, j, T, N)`.** -/
theorem youngBound_all_of_prim {Q T N : ℝ} {k : ℕ} (hk : k ≠ 0) {D : ℕ → ℝ}
    (hD : ∀ j ∈ k.divisors, 0 ≤ D j) (h : ∀ j ∈ k.divisors, YoungBound primΘ Q j T N (D j)) :
    YoungBound allΘ Q k T N (∑ j ∈ k.divisors, D j) := by
  intro α
  have hn : ∑ x ∈ pairs N, ‖coprimeCoeff k α x‖ ^ 2 ≤ ∑ x ∈ pairs N, ‖α x‖ ^ 2 :=
    sum_le_sum fun x _ ↦ by
      unfold coprimeCoeff
      split_ifs
      · exact le_rfl
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
  calc youngSum allΘ Q k T N α
      ≤ ∑ j ∈ k.divisors, youngSum primΘ Q j T N (coprimeCoeff k α) := youngSum_all_le hk α
    _ ≤ ∑ j ∈ k.divisors, D j * ∑ x ∈ pairs N, ‖α x‖ ^ 2 :=
        sum_le_sum fun j hj ↦ (h j hj _).trans (mul_le_mul_of_nonneg_left hn (hD j hj))
    _ = _ := (sum_mul _ _ _).symm

/-! ### Transferring `H1` and `H2` -/

theorem hBound_all_of_prim {F : ℝ → ℕ → ℝ → ℝ → ℝ}
    (hF0 : ∀ Q k T N, 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N → 0 ≤ F Q k T N)
    (hFm : ∀ Q j k T N, 1 ≤ Q → 1 ≤ j → j ≤ k → 1 ≤ T → 1 ≤ N → F Q j T N ≤ F Q k T N)
    (h : HBound primΘ F) : HBound allΘ F := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := h (ε / 2) (by positivity)
  obtain ⟨Cτ, hCτ, hτ⟩ := card_divisors_le_rpow (ε := ε / 2) (by positivity)
  refine ⟨Cτ * C, by positivity, fun Q T N k hQ hk hT hN ↦ ?_⟩
  have hk0 : k ≠ 0 := by omega
  obtain ⟨hX1, -, hkX, -, -⟩ := le_prod_facts hQ hk hT hN
  set X := Q * k * T * N with hXdef
  have hFk := hF0 Q k T N hQ hk hT hN
  have hX : ∀ j ∈ k.divisors,
      C * (Q * j * T * N) ^ (ε / 2) * F Q j T N ≤ C * X ^ (ε / 2) * F Q k T N := by
    intro j hj
    have hjk := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hj)
    have hj1 : 1 ≤ j := Nat.pos_of_mem_divisors hj
    have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hQj : Q * j * T * N ≤ X := by
      simp only [hXdef]
      gcongr
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC0) (hFm Q j k T N hQ hj1 hjk hT hN)
      (hF0 Q j T N hQ hj1 hT hN) (by positivity)
    exact rpow_le_rpow (by positivity) hQj (by positivity)
  refine youngBound_mono (youngBound_all_of_prim hk0
    (D := fun j ↦ C * (Q * j * T * N) ^ (ε / 2) * F Q j T N) ?_ ?_) ?_
  · intro j hj
    have hj1 : 1 ≤ j := Nat.pos_of_mem_divisors hj
    have := hF0 Q j T N hQ hj1 hT hN
    positivity
  · intro j hj
    exact hC Q T N j hQ (Nat.pos_of_mem_divisors hj) hT hN
  · have hXX : X ^ ε = X ^ (ε / 2) * X ^ (ε / 2) := by
      rw [← rpow_add (by linarith)]; ring_nf
    calc ∑ j ∈ k.divisors, C * (Q * j * T * N) ^ (ε / 2) * F Q j T N
        ≤ ∑ j ∈ k.divisors, C * X ^ (ε / 2) * F Q k T N := sum_le_sum hX
      _ = (#k.divisors : ℝ) * (C * X ^ (ε / 2) * F Q k T N) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Cτ * (k : ℝ) ^ (ε / 2)) * (C * X ^ (ε / 2) * F Q k T N) :=
          mul_le_mul_of_nonneg_right (hτ k hk0) (by positivity)
      _ ≤ (Cτ * X ^ (ε / 2)) * (C * X ^ (ε / 2) * F Q k T N) := by
          gcongr
      _ = Cτ * C * X ^ ε * F Q k T N := by rw [hXX]; ring

theorem h1_all_of_prim {e : ℝ} (he : 1 ≤ e) (h : H1 primΘ e) : H1 allΘ e := by
  refine hBound_all_of_prim (F := fun Q k T N ↦ Q ^ 2 * k * T + N ^ e) ?_ ?_ h
  · intro Q k T N hQ hk hT hN
    have : 0 ≤ N ^ e := rpow_nonneg (by linarith) e
    positivity
  · intro Q j k T N hQ hj hjk hT hN
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have : 0 ≤ Q ^ 2 := sq_nonneg Q
    gcongr

theorem h2_all_of_prim {e : ℝ} (he : 1 ≤ e) (h : H2 primΘ e) : H2 allΘ e := by
  refine hBound_all_of_prim (F := fun Q k T N ↦ (Q ^ 2 * k * T) ^ e + N) ?_ ?_ h
  · intro Q k T N hQ hk hT hN
    have : 0 ≤ (Q ^ 2 * k * T) ^ e := rpow_nonneg (by positivity) e
    positivity
  · intro Q j k T N hQ hj hjk hT hN
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    gcongr

/-- **Theorem 1.1 from Theorems 1.5 and 1.6 for primitive `θ`**, the form Young's Section 5
proves (his (5.7)). -/
theorem theorem11_of_prim (T15 : Theorem15' primΘ) (T16 : Theorem16' primΘ) : Theorem11 :=
  theorem11_of_theta T15 T16 (fun _ he1 _ h ↦ h1_all_of_prim he1 h)
    (fun _ he1 _ h ↦ h2_all_of_prim he1 h)

end Young.Hybrid
