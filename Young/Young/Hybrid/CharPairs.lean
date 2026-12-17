/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.PrimDetect

/-!
# Pairs of characters with a given conductor of the quotient (Theorem 1.5, stage C)

Lemma 4.6, Corollary 4.7 and Lemma 4.9 of the paper. Write `G_q` for the characters mod `q`, and
for `r ∣ q` view `G_r ⊆ G_q` through `changeLevel`.

Instead of a transversal of `G_q / G_r`, we average over all `γ ∈ G_q` with weight `1/|G_r|`;
each pair `(χ₁, χ₂)` with `χ₁⁻¹ χ₂ ∈ G_r` arises from exactly `|G_r|` triples `(γ, ψ₁, ψ₂)`.

* `sum_pairs_factorsThrough_eq` (Lemma 4.6):
  `Σ_{χ₁⁻¹χ₂ ∈ G_r} F(χ₁, χ₂) = |G_r|⁻¹ Σ_{γ ∈ G_q} Σ_{ψ₁, ψ₂ ∈ G_r} F(γψ₁, γψ₂)`.
* `sum_pairs_conductor_eq` (Corollary 4.7): with `cond(χ₁⁻¹χ₂) = r` the right side gets the
  factor `Σ_u c_r(u) ψ₁⁻¹(u) ψ₂(u)`, which separates `ψ₁` from `ψ₂`.
* `normSq_sum_char_eq` (Lemma 4.9, (4.14)):
  `|Σ_θ b_θ|² = Σ_{k' ∣ k} |G_{k'}|⁻¹ Σ_{δ ∈ G_k} Σ_u c_{k'}(u) (Σ_{θ'} b_{δθ'} θ'(u)) conj(…)`.
-/

open Finset DirichletCharacter
open scoped ComplexConjugate

namespace Young.Hybrid

variable {q r : ℕ} [NeZero q] [NeZero r]

open scoped Classical in
/-- Pairs with `χ₁⁻¹ χ₂` of level `r`: `χ₂ = χ₁ ψ` with `ψ ∈ G_r`. -/
theorem sum_pairs_factorsThrough (hr : r ∣ q)
    (F : DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℂ) :
    ∑ χ₁, ∑ χ₂ ∈ univ.filter (fun χ₂ ↦ (χ₁⁻¹ * χ₂).FactorsThrough r), F χ₁ χ₂ =
      ∑ χ₁, ∑ ψ : DirichletCharacter ℂ r, F χ₁ (χ₁ * changeLevel hr ψ) := by
  refine sum_congr rfl fun χ₁ _ ↦ ?_
  symm
  refine sum_bij (fun ψ _ ↦ χ₁ * changeLevel hr ψ) (fun ψ _ ↦ ?_) (fun ψ₁ _ ψ₂ _ h ↦ ?_)
    (fun χ₂ hχ₂ ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_filter, inv_mul_cancel_left]
    exact ⟨mem_univ _, changeLevel_factorsThrough ψ hr⟩
  · exact changeLevel_injective hr (mul_left_cancel h)
  · rw [mem_filter] at hχ₂
    obtain ⟨-, h⟩ := hχ₂
    refine ⟨h.χ₀, mem_univ _, ?_⟩
    have := h.eq_changeLevel
    rw [← this, mul_inv_cancel_left]

/-- Averaging over `γ`: `Σ_{χ₁} Σ_ψ F(χ₁, χ₁ψ) = |G_r|⁻¹ Σ_γ Σ_{ψ₁, ψ₂} F(γψ₁, γψ₂)`. -/
theorem sum_mul_changeLevel_eq_avg (hr : r ∣ q)
    (F : DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℂ) :
    ∑ χ₁, ∑ ψ : DirichletCharacter ℂ r, F χ₁ (χ₁ * changeLevel hr ψ) =
      (Fintype.card (DirichletCharacter ℂ r) : ℂ)⁻¹ *
        ∑ γ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ r, ∑ ψ₂ : DirichletCharacter ℂ r,
          F (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂) := by
  have hc : (Fintype.card (DirichletCharacter ℂ r) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [eq_inv_mul_iff_mul_eq₀ hc]
  conv_rhs => rw [sum_comm]
  have key : ∀ ψ₁ : DirichletCharacter ℂ r,
      ∑ γ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ r,
        F (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂) =
      ∑ χ₁, ∑ ψ : DirichletCharacter ℂ r, F χ₁ (χ₁ * changeLevel hr ψ) := by
    intro ψ₁
    rw [← Equiv.sum_comp (Equiv.mulRight (changeLevel hr ψ₁)⁻¹)]
    refine sum_congr rfl fun χ₁ _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft ψ₁)]
    refine sum_congr rfl fun ψ _ ↦ ?_
    simp only [Equiv.coe_mulRight, Equiv.coe_mulLeft, map_mul]
    congr 1 <;> group
  rw [sum_congr rfl fun ψ₁ _ ↦ key ψ₁, sum_const, card_univ, nsmul_eq_mul]

open scoped Classical in
/-- **Lemma 4.6** (averaged form). -/
theorem sum_pairs_factorsThrough_eq (hr : r ∣ q)
    (F : DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℂ) :
    ∑ χ₁, ∑ χ₂ ∈ univ.filter (fun χ₂ ↦ (χ₁⁻¹ * χ₂).FactorsThrough r), F χ₁ χ₂ =
      (Fintype.card (DirichletCharacter ℂ r) : ℂ)⁻¹ *
        ∑ γ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ r, ∑ ψ₂ : DirichletCharacter ℂ r,
          F (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂) := by
  rw [sum_pairs_factorsThrough hr, sum_mul_changeLevel_eq_avg hr]

open scoped Classical in
/-- **Corollary 4.7** (separation of variables). -/
theorem sum_pairs_conductor_eq (hr : r ∣ q)
    (F : DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℂ) :
    ∑ χ₁, ∑ χ₂ ∈ univ.filter (fun χ₂ ↦ (χ₁⁻¹ * χ₂).conductor = r), F χ₁ χ₂ =
      (Fintype.card (DirichletCharacter ℂ r) : ℂ)⁻¹ *
        ∑ γ : DirichletCharacter ℂ q, ∑ u : (ZMod r)ˣ, cPrim r u *
          ∑ ψ₁ : DirichletCharacter ℂ r, ∑ ψ₂ : DirichletCharacter ℂ r,
            ψ₁⁻¹ u * ψ₂ u * F (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂) := by
  set G : DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℂ :=
    fun χ₁ χ₂ ↦ if (χ₁⁻¹ * χ₂).conductor = r then F χ₁ χ₂ else 0
  have h1 : ∀ χ₁ : DirichletCharacter ℂ q,
      ∑ χ₂ ∈ univ.filter (fun χ₂ ↦ (χ₁⁻¹ * χ₂).conductor = r), F χ₁ χ₂ =
      ∑ χ₂ ∈ univ.filter (fun χ₂ ↦ (χ₁⁻¹ * χ₂).FactorsThrough r), G χ₁ χ₂ := by
    intro χ₁
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun χ₂ _ ↦ ?_
    simp only [G]
    by_cases h : (χ₁⁻¹ * χ₂).conductor = r
    · have : (χ₁⁻¹ * χ₂).FactorsThrough r := by
        rw [← mem_conductorSet_iff, mem_conductorSet_iff_conductor_dvd _ hr, h]
      simp [h, this]
    · simp [h]
  rw [sum_congr rfl fun χ₁ _ ↦ h1 χ₁, sum_pairs_factorsThrough_eq hr G]
  congr 1
  refine sum_congr rfl fun γ _ ↦ ?_
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun ψ₁ _ ↦ ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun ψ₂ _ ↦ ?_
  have hq : (γ * changeLevel hr ψ₁)⁻¹ * (γ * changeLevel hr ψ₂) = changeLevel hr (ψ₁⁻¹ * ψ₂) := by
    rw [map_mul, map_inv]; group
  have hprim := sum_cPrim_mul (ψ₁⁻¹ * ψ₂)
  have h2 : ∑ u : (ZMod r)ˣ, cPrim r u * (ψ₁⁻¹ ↑u * ψ₂ ↑u *
      F (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂)) =
      (∑ u : (ZMod r)ˣ, cPrim r u * (ψ₁⁻¹ * ψ₂) ↑u) *
        F (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂) := by
    rw [sum_mul]; exact sum_congr rfl fun u _ ↦ by rw [MulChar.mul_apply]; ring
  rw [h2, hprim]
  simp only [G, hq, conductor_changeLevel (ψ₁⁻¹ * ψ₂) hr, ← isPrimitive_def]
  split_ifs <;> simp

theorem neZero_of_dvd {k k' : ℕ} [NeZero k] (hk : k' ∣ k) : NeZero k' :=
  ⟨fun h ↦ by subst h; exact NeZero.ne k (zero_dvd_iff.1 hk)⟩

/-- `A_{δ,u} = Σ_{ψ mod k'} b_{δψ} ψ⁻¹(u)`. -/
noncomputable def splitA {k k' : ℕ} [NeZero k'] (hk : k' ∣ k) (b : DirichletCharacter ℂ k → ℂ)
    (δ : DirichletCharacter ℂ k) (u : (ZMod k')ˣ) : ℂ :=
  ∑ ψ : DirichletCharacter ℂ k', b (δ * changeLevel hk ψ) * ψ⁻¹ u

/-- The `k'`-term of (4.14): `|G_{k'}|⁻¹ Σ_δ Σ_u c_{k'}(u) |A_{δ,u}|²`. -/
noncomputable def splitTerm {k : ℕ} [NeZero k] (b : DirichletCharacter ℂ k → ℂ) (k' : ℕ)
    (hk : k' ∣ k) : ℂ :=
  haveI := neZero_of_dvd hk
  (Fintype.card (DirichletCharacter ℂ k') : ℂ)⁻¹ *
    ∑ δ : DirichletCharacter ℂ k, ∑ u : (ZMod k')ˣ,
      cPrim k' u * (splitA hk b δ u * conj (splitA hk b δ u))

/-- **Lemma 4.9**, form (4.14): `|Σ_θ b_θ|² = Σ_{k' ∣ k} |G_{k'}|⁻¹ Σ_δ Σ_u c_{k'}(u) |A_{δ,u}|²`. -/
theorem normSq_sum_char_eq {k : ℕ} [NeZero k] (b : DirichletCharacter ℂ k → ℂ) :
    (∑ θ, b θ) * conj (∑ θ, b θ) =
      ∑ k' ∈ k.divisors.attach, splitTerm b k' (Nat.dvd_of_mem_divisors k'.2) := by
  classical
  rw [map_sum, sum_mul_sum]
  have hfib : ∀ θ₁ : DirichletCharacter ℂ k, ∑ θ₂, b θ₁ * conj (b θ₂) =
      ∑ k' ∈ k.divisors, ∑ θ₂ ∈ univ.filter (fun θ₂ ↦ (θ₁⁻¹ * θ₂).conductor = k'),
        b θ₁ * conj (b θ₂) := by
    intro θ₁
    rw [sum_fiberwise_of_maps_to (g := fun θ₂ ↦ (θ₁⁻¹ * θ₂).conductor)]
    intro θ₂ _
    exact Nat.mem_divisors.2 ⟨conductor_dvd_level _, NeZero.ne k⟩
  rw [sum_congr rfl fun θ₁ _ ↦ hfib θ₁, sum_comm, ← sum_attach]
  refine sum_congr rfl fun k' _ ↦ ?_
  have hk := Nat.dvd_of_mem_divisors k'.2
  haveI := neZero_of_dvd hk
  rw [sum_pairs_conductor_eq hk (fun θ₁ θ₂ ↦ b θ₁ * conj (b θ₂)), splitTerm]
  congr 1
  refine sum_congr rfl fun δ _ ↦ sum_congr rfl fun u _ ↦ ?_
  congr 1
  rw [splitA, map_sum, sum_mul_sum]
  refine sum_congr rfl fun ψ₁ _ ↦ sum_congr rfl fun ψ₂ _ ↦ ?_
  have : conj (ψ₂⁻¹ (u : ZMod k')) = ψ₂ u := by
    rw [show conj (ψ₂⁻¹ (u : ZMod k')) = star (ψ₂⁻¹ (u : ZMod k')) from rfl,
      MulChar.star_apply', inv_inv]
  rw [map_mul, this]
  ring

/-- The `r'`-term of the pair decomposition: `|G_{r'}|⁻¹ Σ_γ Σ_u c_{r'}(u) Σ_{ψ₁, ψ₂} ψ₁⁻¹(u) ψ₂(u)
H(γψ₁, γψ₂)`. -/
noncomputable def pairAvg {R : ℕ} [NeZero R]
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) (r' : ℕ) (hr : r' ∣ R) : ℂ :=
  haveI := neZero_of_dvd hr
  (Fintype.card (DirichletCharacter ℂ r') : ℂ)⁻¹ *
    ∑ γ : DirichletCharacter ℂ R, ∑ u : (ZMod r')ˣ, cPrim r' u *
      ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r',
        ψ₁⁻¹ u * ψ₂ u * H (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂)

/-- **Pairs of characters mod `R`, by the conductor `r'` of `χ₁⁻¹χ₂`** (Lemma 4.9 for a general
kernel): `Σ_{χ₁, χ₂} H(χ₁, χ₂) = Σ_{r' ∣ R} pairAvg H r'`. -/
theorem sum_pairs_decomp {R : ℕ} [NeZero R]
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) :
    ∑ χ₁, ∑ χ₂, H χ₁ χ₂ =
      ∑ r' ∈ R.divisors.attach, pairAvg H r' (Nat.dvd_of_mem_divisors r'.2) := by
  classical
  have hfib : ∀ χ₁ : DirichletCharacter ℂ R, ∑ χ₂, H χ₁ χ₂ =
      ∑ r' ∈ R.divisors, ∑ χ₂ ∈ univ.filter (fun χ₂ ↦ (χ₁⁻¹ * χ₂).conductor = r'), H χ₁ χ₂ := by
    intro χ₁
    rw [sum_fiberwise_of_maps_to (g := fun χ₂ ↦ (χ₁⁻¹ * χ₂).conductor)]
    intro χ₂ _
    exact Nat.mem_divisors.2 ⟨conductor_dvd_level _, NeZero.ne R⟩
  rw [sum_congr rfl fun χ₁ _ ↦ hfib χ₁, sum_comm, ← sum_attach]
  refine sum_congr rfl fun r' _ ↦ ?_
  have hr := Nat.dvd_of_mem_divisors r'.2
  haveI := neZero_of_dvd hr
  rw [sum_pairs_conductor_eq hr H, pairAvg]

end Young.Hybrid
