/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Glue411
import Young.Hybrid.Multiplicity

/-!
# Summing the outer tuples (Theorem 1.5, stage E2)

* `cfgN₁_total`: `Σ_{ν, θ} N₁(o; ν, θ) = Σ_{a} Σ_{χ mod a X₁} Σ_θ ‖β_{a X₁, χ, θ}‖²` (CRT, `sum_char_split3`).
* `sum_outer_le₁`: `Σ_o Σ_a g(a X₁(o)) ≤ Σ_q C (qQ)^ε g(q)` (multiplicity (4.25)).
* `pairs_bound_total`: if each outer tuple's configurations are bounded by `B` in total, then
  `|Σ_{pairs} F| ≤ B C Q^{2ε} Σ_{q, χ, θ} ‖β_{q, χ, θ}‖²`.
-/

open Finset DirichletCharacter

namespace Young.Hybrid

variable {k : ℕ}

open scoped Classical in
/-- **(4.25)** for the second modulus. -/
theorem card_outer_fibre_le₂ {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q q₂ : ℕ) (A B : Finset ℕ), A ⊆ Icc 1 Q → 0 ∉ B → q₂ ≠ 0 →
      (#(((A ×ˢ B).image fun x ↦ outer x.1 x.2).filter fun o ↦
        ∃ x, validInner A B o x ∧ x.2 * oX₂ o = q₂) : ℝ) ≤
          C * (q₂ : ℝ) ^ ε * (Q : ℝ) ^ ε := by
  obtain ⟨C, hC, hCb⟩ := card_smooth_le hε
  refine ⟨C, hC, fun Q q₂ A B hA hB hq₂ ↦ ?_⟩
  have hA0 : 0 ∉ A := fun h ↦ by have := mem_Icc.1 (hA h); omega
  have hsub : (((A ×ˢ B).image fun x ↦ outer x.1 x.2).filter fun o ↦
      ∃ x, validInner A B o x ∧ x.2 * oX₂ o = q₂) ⊆ A.image fun q₁ ↦ outer q₁ q₂ := by
    intro o ho
    rw [mem_filter] at ho
    obtain ⟨ho, x, hx, hq⟩ := ho
    have := outer_of_validInner hA0 hB ho hx
    rw [hq] at this
    exact mem_image.2 ⟨x.1 * oX₁ o, hx.1, this⟩
  calc (#(((A ×ˢ B).image fun x ↦ outer x.1 x.2).filter fun o ↦
        ∃ x, validInner A B o x ∧ x.2 * oX₂ o = q₂) : ℝ)
      ≤ #(A.image fun q₁ ↦ outer q₁ q₂) := by exact_mod_cast card_le_card hsub
    _ ≤ #(smoothSet q₂ Q) := by exact_mod_cast card_image_outer_left q₂ hA
    _ ≤ C * (q₂ : ℝ) ^ ε * (Q : ℝ) ^ ε := hCb q₂ Q hq₂

theorem mem_validSet {Qs : Finset ℕ} {o : ℕ × ℕ × ℕ × ℕ × ℕ} {x : ℕ × ℕ}
    (hx : x ∈ validSet Qs o) : validInner Qs Qs o x := by
  classical
  unfold validSet at hx
  exact (mem_filter.1 hx).2

theorem cfgN₁_total {Qs : Finset ℕ} (h0 : 0 ∉ Qs) {o : ℕ × ℕ × ℕ × ℕ × ℕ}
    (ho : o ∈ (Qs ×ˢ Qs).image fun x ↦ outer x.1 x.2)
    (nrm : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ) :
    ∑ ν, ∑ θ, cfgN₁ Qs o nrm ν θ = ∑ a ∈ (validSet Qs o).image Prod.fst,
      ∑ χ : DirichletCharacter ℂ (a * oX₁ o), ∑ θ, nrm (a * oX₁ o) χ θ ^ 2 := by
  obtain ⟨⟨q₁, q₂⟩, -, rfl⟩ := mem_image.1 ho
  unfold cfgN₁
  refine ((sum_congr rfl fun ν _ ↦ sum_comm).trans sum_comm).trans ?_
  refine sum_congr rfl fun a ha ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
  have hv := mem_validSet hx
  have hx1 : x.1 ≠ 0 := fun h ↦ h0 (by have := hv.1; rw [h, zero_mul] at this; exact this)
  have hc : Nat.Coprime x.1 ((qP q₁ q₂ * qM q₁ q₂) * qR q₁ q₂) :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hv.2.2.1
  have := sum_char_split3 hx1 (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _) hc
    (coprime_outer_R q₁ q₂) (fun χ ↦ ∑ θ : DirichletCharacter ℂ k,
      nrm (x.1 * oX₁ (outer q₁ q₂)) χ θ ^ 2)
  refine Eq.trans ?_ this.symm
  exact ((sum_congr rfl fun ν _ ↦ pull2 _ _ _ _).trans (pull2 _ _ _ _))

theorem cfgN₂_total {Qs : Finset ℕ} (h0 : 0 ∉ Qs) {o : ℕ × ℕ × ℕ × ℕ × ℕ}
    (ho : o ∈ (Qs ×ˢ Qs).image fun x ↦ outer x.1 x.2)
    (nrm : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ) :
    ∑ ν, ∑ θ, cfgN₂ Qs o nrm ν θ = ∑ b ∈ (validSet Qs o).image Prod.snd,
      ∑ χ : DirichletCharacter ℂ (b * oX₂ o), ∑ θ, nrm (b * oX₂ o) χ θ ^ 2 := by
  obtain ⟨⟨q₁, q₂⟩, -, rfl⟩ := mem_image.1 ho
  unfold cfgN₂
  refine ((sum_congr rfl fun ν _ ↦ sum_comm).trans sum_comm).trans ?_
  refine sum_congr rfl fun b hb ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
  have hv := mem_validSet hx
  have hx2 : x.2 ≠ 0 := fun h ↦ h0 (by have := hv.2.1; rw [h, zero_mul] at this; exact this)
  have hc : Nat.Coprime x.2 ((qP q₂ q₁ * qM q₂ q₁) * qR q₁ q₂) :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hv.2.2.2.1
  have := sum_char_split3 hx2 (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _) hc
    (coprime_outer_R' q₁ q₂) (fun χ ↦ ∑ θ : DirichletCharacter ℂ k,
      nrm (x.2 * oX₂ (outer q₁ q₂)) χ θ ^ 2)
  refine Eq.trans ?_ this.symm
  exact ((sum_congr rfl fun ν _ ↦ pull2 _ _ _ _).trans (pull2 _ _ _ _))

theorem oX₁_ne_zero {Qs : Finset ℕ} {o : ℕ × ℕ × ℕ × ℕ × ℕ}
    (ho : o ∈ (Qs ×ˢ Qs).image fun x ↦ outer x.1 x.2) : oX₁ o ≠ 0 := by
  obtain ⟨⟨q₁, q₂⟩, -, rfl⟩ := mem_image.1 ho
  exact mul_ne_zero (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _)

theorem oX₂_ne_zero {Qs : Finset ℕ} {o : ℕ × ℕ × ℕ × ℕ × ℕ}
    (ho : o ∈ (Qs ×ˢ Qs).image fun x ↦ outer x.1 x.2) : oX₂ o ≠ 0 := by
  obtain ⟨⟨q₁, q₂⟩, -, rfl⟩ := mem_image.1 ho
  exact mul_ne_zero (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _)

open scoped Classical in
/-- **Summing over the outer tuples, side 1.** -/
theorem sum_outer_le₁ {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : ℕ) (Qs : Finset ℕ), Qs ⊆ Icc 1 Q → ∀ G : ℕ → ℝ, (∀ q, 0 ≤ G q) →
      ∑ o ∈ (Qs ×ˢ Qs).image (fun x ↦ outer x.1 x.2),
        ∑ a ∈ (validSet Qs o).image Prod.fst, G (a * oX₁ o) ≤
      C * (Q : ℝ) ^ (2 * ε) * ∑ q ∈ Qs, G q := by
  obtain ⟨C, hC, hCb⟩ := card_outer_fibre_le hε
  refine ⟨C, hC, fun Q Qs hQs G hG ↦ ?_⟩
  have h0 : 0 ∉ Qs := fun h ↦ by have := mem_Icc.1 (hQs h); omega
  set O := (Qs ×ˢ Qs).image (fun x ↦ outer x.1 x.2)
  have step1 : ∀ o ∈ O, ∑ a ∈ (validSet Qs o).image Prod.fst, G (a * oX₁ o) =
      ∑ q ∈ Qs, if (∃ x, validInner Qs Qs o x ∧ x.1 * oX₁ o = q) ∧
        q ∈ ((validSet Qs o).image Prod.fst).image (· * oX₁ o) then G q else 0 := by
    intro o ho
    rw [← sum_image (f := G) (g := (· * oX₁ o)) fun a _ b _ h ↦
      Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (oX₁_ne_zero ho)) h]
    rw [← sum_filter]
    refine sum_subset (fun q hq ↦ ?_) (fun q hq hq' ↦ ?_)
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hq
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      have hv := mem_validSet hx
      exact mem_filter.2 ⟨hv.1, ⟨x, hv, rfl⟩, hq⟩
    · exact absurd (mem_filter.1 hq).2.2 hq'
  calc ∑ o ∈ O, ∑ a ∈ (validSet Qs o).image Prod.fst, G (a * oX₁ o)
      ≤ ∑ o ∈ O, ∑ q ∈ Qs, if ∃ x, validInner Qs Qs o x ∧ x.1 * oX₁ o = q then G q else 0 := by
        refine sum_le_sum fun o ho ↦ ?_
        rw [step1 o ho]
        refine sum_le_sum fun q _ ↦ ?_
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd h1.1 h2
        · exact hG q
        · exact le_rfl
    _ = ∑ q ∈ Qs, (#(O.filter fun o ↦ ∃ x, validInner Qs Qs o x ∧ x.1 * oX₁ o = q) : ℝ) * G q := by
        rw [sum_comm]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ Qs, C * (Q : ℝ) ^ (2 * ε) * G q := by
        refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (hG q)
        have hq1 := mem_Icc.1 (hQs hq)
        refine (hCb Q q Qs Qs h0 hQs (by omega)).trans ?_
        have : (q : ℝ) ^ ε ≤ (Q : ℝ) ^ ε :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq1.2) hε.le
        rw [mul_assoc, show (2 * ε) = ε + ε by ring,
          Real.rpow_add (by have : (1 : ℝ) ≤ Q := by exact_mod_cast hq1.1.trans hq1.2
                            linarith)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity))
          (by linarith)
    _ = _ := by rw [mul_sum]

open scoped Classical in
/-- **Summing over the outer tuples, side 2.** -/
theorem sum_outer_le₂ {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : ℕ) (Qs : Finset ℕ), Qs ⊆ Icc 1 Q → ∀ G : ℕ → ℝ, (∀ q, 0 ≤ G q) →
      ∑ o ∈ (Qs ×ˢ Qs).image (fun x ↦ outer x.1 x.2),
        ∑ a ∈ (validSet Qs o).image Prod.snd, G (a * oX₂ o) ≤
      C * (Q : ℝ) ^ (2 * ε) * ∑ q ∈ Qs, G q := by
  obtain ⟨C, hC, hCb⟩ := card_outer_fibre_le₂ hε
  refine ⟨C, hC, fun Q Qs hQs G hG ↦ ?_⟩
  have h0 : 0 ∉ Qs := fun h ↦ by have := mem_Icc.1 (hQs h); omega
  set O := (Qs ×ˢ Qs).image (fun x ↦ outer x.1 x.2)
  have step1 : ∀ o ∈ O, ∑ a ∈ (validSet Qs o).image Prod.snd, G (a * oX₂ o) =
      ∑ q ∈ Qs, if (∃ x, validInner Qs Qs o x ∧ x.2 * oX₂ o = q) ∧
        q ∈ ((validSet Qs o).image Prod.snd).image (· * oX₂ o) then G q else 0 := by
    intro o ho
    rw [← sum_image (f := G) (g := (· * oX₂ o)) fun a _ b _ h ↦
      Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (oX₂_ne_zero ho)) h]
    rw [← sum_filter]
    refine sum_subset (fun q hq ↦ ?_) (fun q hq hq' ↦ ?_)
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hq
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      have hv := mem_validSet hx
      exact mem_filter.2 ⟨hv.2.1, ⟨x, hv, rfl⟩, hq⟩
    · exact absurd (mem_filter.1 hq).2.2 hq'
  calc ∑ o ∈ O, ∑ a ∈ (validSet Qs o).image Prod.snd, G (a * oX₂ o)
      ≤ ∑ o ∈ O, ∑ q ∈ Qs, if ∃ x, validInner Qs Qs o x ∧ x.2 * oX₂ o = q then G q else 0 := by
        refine sum_le_sum fun o ho ↦ ?_
        rw [step1 o ho]
        refine sum_le_sum fun q _ ↦ ?_
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd h1.1 h2
        · exact hG q
        · exact le_rfl
    _ = ∑ q ∈ Qs, (#(O.filter fun o ↦ ∃ x, validInner Qs Qs o x ∧ x.2 * oX₂ o = q) : ℝ) * G q := by
        rw [sum_comm]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ Qs, C * (Q : ℝ) ^ (2 * ε) * G q := by
        refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (hG q)
        have hq1 := mem_Icc.1 (hQs hq)
        refine (hCb Q q Qs Qs hQs h0 (by omega)).trans ?_
        have : (q : ℝ) ^ ε ≤ (Q : ℝ) ^ ε :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq1.2) hε.le
        rw [mul_assoc, show (2 * ε) = ε + ε by ring,
          Real.rpow_add (by have : (1 : ℝ) ≤ Q := by exact_mod_cast hq1.1.trans hq1.2
                            linarith)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity))
          (by linarith)
    _ = _ := by rw [mul_sum]

/-- **All pairs, with the outer tuples summed.** -/
theorem pairs_bound_total {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : ℕ) (Qs : Finset ℕ), Qs ⊆ Icc 1 Q → (hk : k ≠ 0) →
      ∀ (F : (q₁ : ℕ) → DirichletCharacter ℂ q₁ → DirichletCharacter ℂ k →
        (q₂ : ℕ) → DirichletCharacter ℂ q₂ → DirichletCharacter ℂ k → ℂ)
      (nrm : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ)
      (Bc : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ → ℝ) (B : ℝ),
      (∀ o ∈ (Qs ×ˢ Qs).image (fun x ↦ outer x.1 x.2), CfgBound Qs o F nrm (Bc o)) →
      (∀ o ∈ (Qs ×ˢ Qs).image (fun x ↦ outer x.1 x.2),
        ∑ r' ∈ o.2.2.2.2.divisors, ∑ k' ∈ k.divisors,
          (#r'.divisors : ℝ) * (#k'.divisors : ℝ) * Bc o r' k' ≤ B) →
      ‖∑ q₁ ∈ Qs, ∑ χ₁ : DirichletCharacter ℂ q₁, ∑ θ₁ : DirichletCharacter ℂ k,
        ∑ q₂ ∈ Qs, ∑ χ₂ : DirichletCharacter ℂ q₂, ∑ θ₂ : DirichletCharacter ℂ k,
          F q₁ χ₁ θ₁ q₂ χ₂ θ₂‖ ≤
        B * (C * (Q : ℝ) ^ (2 * ε)) * ∑ q ∈ Qs, ∑ χ : DirichletCharacter ℂ q,
          ∑ θ : DirichletCharacter ℂ k, nrm q χ θ ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := sum_outer_le₁ hε
  obtain ⟨C₂, hC₂, h₂⟩ := sum_outer_le₂ hε
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun Q Qs hQs hk F nrm Bc B hB hBs ↦ ?_⟩
  have h0 : 0 ∉ Qs := fun h ↦ by have := mem_Icc.1 (hQs h); omega
  set O := (Qs ×ˢ Qs).image (fun x ↦ outer x.1 x.2)
  set W := ∑ q ∈ Qs, ∑ χ : DirichletCharacter ℂ q, ∑ θ : DirichletCharacter ℂ k, nrm q χ θ ^ 2
  have hW : 0 ≤ W := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hG : ∀ q, 0 ≤ ∑ χ : DirichletCharacter ℂ q, ∑ θ : DirichletCharacter ℂ k, nrm q χ θ ^ 2 :=
    fun q ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  set n₁ : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ := fun o ↦ ∑ ν, ∑ θ, cfgN₁ Qs o nrm ν θ
  set n₂ : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ := fun o ↦ ∑ ν, ∑ θ, cfgN₂ Qs o nrm ν θ
  have hn₁ : ∀ o, 0 ≤ n₁ o := fun o ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    cfgN₁_nonneg _ _ _ _ _
  have hn₂ : ∀ o, 0 ≤ n₂ o := fun o ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    cfgN₂_nonneg _ _ _ _ _
  have main := pairs_bound hk Qs h0 F nrm Bc hB
  rcases O.eq_empty_or_nonempty with hO | ⟨o₀, ho₀⟩
  · have : Qs = ∅ := by
      by_contra h
      obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 h
      have : (fun x : ℕ × ℕ ↦ outer x.1 x.2) (q, q) ∈ O :=
        mem_image_of_mem _ (mem_product.2 ⟨hq, hq⟩)
      rw [hO] at this; exact absurd this (notMem_empty _)
    clear main
    subst this
    simp only [W, sum_empty, mul_zero, norm_zero, le_refl]
  have hB0 : 0 ≤ B := by
    refine le_trans ?_ (hBs o₀ ho₀)
    refine sum_nonneg fun r' hr ↦ sum_nonneg fun k' hk' ↦ ?_
    have := (hB o₀ ho₀ r' hr k' hk').1
    positivity
  have hsq : ∀ o, Real.sqrt (n₁ o) * Real.sqrt (n₂ o) ≤ (n₁ o + n₂ o) / 2 := fun o ↦ by
    nlinarith [sq_nonneg (Real.sqrt (n₁ o) - Real.sqrt (n₂ o)), Real.sq_sqrt (hn₁ o),
      Real.sq_sqrt (hn₂ o)]
  have hs₁ : ∑ o ∈ O, n₁ o ≤ C₁ * (Q : ℝ) ^ (2 * ε) * W := by
    rw [sum_congr rfl fun o ho ↦ cfgN₁_total h0 ho nrm]
    exact h₁ Q Qs hQs _ hG
  have hs₂ : ∑ o ∈ O, n₂ o ≤ C₂ * (Q : ℝ) ^ (2 * ε) * W := by
    rw [sum_congr rfl fun o ho ↦ cfgN₂_total h0 ho nrm]
    exact h₂ Q Qs hQs _ hG
  have hQ : 0 ≤ (Q : ℝ) ^ (2 * ε) := by positivity
  refine main.trans ?_
  calc ∑ o ∈ O, ∑ r' ∈ o.2.2.2.2.divisors, ∑ k' ∈ k.divisors,
        (#r'.divisors : ℝ) * (#k'.divisors : ℝ) * Bc o r' k' * Real.sqrt (n₁ o) * Real.sqrt (n₂ o)
      = ∑ o ∈ O, (∑ r' ∈ o.2.2.2.2.divisors, ∑ k' ∈ k.divisors,
          (#r'.divisors : ℝ) * (#k'.divisors : ℝ) * Bc o r' k') *
            (Real.sqrt (n₁ o) * Real.sqrt (n₂ o)) := by
        refine sum_congr rfl fun o _ ↦ ?_
        rw [sum_mul]
        refine sum_congr rfl fun r' _ ↦ ?_
        rw [sum_mul]
        exact sum_congr rfl fun k' _ ↦ by ring
    _ ≤ ∑ o ∈ O, B * ((n₁ o + n₂ o) / 2) := by
        refine sum_le_sum fun o ho ↦ ?_
        exact mul_le_mul (hBs o ho) (hsq o) (by positivity) hB0
    _ = B / 2 * (∑ o ∈ O, n₁ o + ∑ o ∈ O, n₂ o) := by
        rw [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun o _ ↦ by ring
    _ ≤ B / 2 * (C₁ * (Q : ℝ) ^ (2 * ε) * W + C₂ * (Q : ℝ) ^ (2 * ε) * W) :=
        mul_le_mul_of_nonneg_left (add_le_add hs₁ hs₂) (by positivity)
    _ ≤ B / 2 * (max C₁ C₂ * (Q : ℝ) ^ (2 * ε) * W + max C₁ C₂ * (Q : ℝ) ^ (2 * ε) * W) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = _ := by ring

end Young.Hybrid
