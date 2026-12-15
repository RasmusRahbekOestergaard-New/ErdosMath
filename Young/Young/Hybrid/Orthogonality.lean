/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Lemma54

/-!
# Orthogonality and the diagonal (first steps of Young's Proposition 5.5)

* `sum_char_mul_conj`: `∑_{ψ mod m} ψ(u) \bar ψ(v) = φ(m) 1[(v, m) = 1, u ≡ v (mod m)]`.
* `sum_norm_sq_lam1`: expanding `∑_{ψ mod m} |∑ α_{a,b} λ_{ψ,t}(a, b)|²` by orthogonality, which
  leaves the pairs with `a₁b₂ ≡ a₂b₁ (mod m)`, weighted by `(a₁b₂/(a₂b₁))^{it}`.
* `eq_of_mul_eq`: on coprime pairs, `a₁b₂ = a₂b₁` forces `(a₁, b₁) = (a₂, b₂)`, so the diagonal
  `a₁b₂ = a₂b₁` of Young's (5.26) is exactly `x = y`.
* `sum_norm_sq_lam1_diag`: the diagonal part is `φ(m) ∑_{(ab, m) = 1} |α_{a,b}|²`.
-/

open Finset

namespace Young.Hybrid

theorem conj_char_eq_inv {m : ℕ} (ψ : DirichletCharacter ℂ m) {v : ZMod m} (hv : IsUnit v) :
    (starRingEnd ℂ) (ψ v) = ψ v⁻¹ := by
  have h1 : ψ v * ψ v⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit _ hv, map_one]
  have h2 : ψ v * (starRingEnd ℂ) (ψ v) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    obtain ⟨u, rfl⟩ := hv
    rw [ψ.unit_norm_eq_one u]; norm_num
  have h0 : ψ v ≠ 0 := by
    intro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ h0 (h2.trans h1.symm)

/-- **Orthogonality**: `∑_{ψ mod m} ψ(u) \bar{ψ(v)} = φ(m)` if `(v, m) = 1` and `u ≡ v (mod m)`,
and `0` otherwise. -/
theorem sum_char_mul_conj {m : ℕ} [NeZero m] (u v : ℕ) :
    ∑ ψ : DirichletCharacter ℂ m, ψ u * (starRingEnd ℂ) (ψ v) =
      if Nat.Coprime v m ∧ (u : ZMod m) = v then (m.totient : ℂ) else 0 := by
  by_cases hv : Nat.Coprime v m
  · have hu : IsUnit (v : ZMod m) := (ZMod.isUnit_iff_coprime v m).2 hv
    have := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (u : ZMod m)
    have e : ∑ ψ : DirichletCharacter ℂ m, ψ u * (starRingEnd ℂ) (ψ v) =
        ∑ ψ : DirichletCharacter ℂ m, ψ (v : ZMod m)⁻¹ * ψ (u : ZMod m) :=
      sum_congr rfl fun ψ _ ↦ by rw [conj_char_eq_inv ψ hu, mul_comm]
    rw [e, this]
    exact if_congr ⟨fun h ↦ ⟨hv, h.symm⟩, fun h ↦ h.2.symm⟩ rfl rfl
  · have h0 : ∀ ψ : DirichletCharacter ℂ m, ψ v = 0 := fun ψ ↦ char_natCast_eq_zero ψ hv
    simp [h0, hv]

/-- `λ_{ψ,t}(x) \bar{λ_{ψ,t}(y)} = ψ(a₁b₂) \bar{ψ(a₂b₁)} e^{it(log a₁b₂ − log a₂b₁)}`. -/
theorem lam1_mul_conj {m : ℕ} (ψ : DirichletCharacter ℂ m) (t : ℝ) {x y : ℕ × ℕ}
    (hx1 : 1 ≤ x.1) (hx2 : 1 ≤ x.2) (hy1 : 1 ≤ y.1) (hy2 : 1 ≤ y.2) :
    lam1 ψ t x * (starRingEnd ℂ) (lam1 ψ t y) =
      ψ (x.1 * y.2 : ℕ) * (starRingEnd ℂ) (ψ (y.1 * x.2 : ℕ)) *
        Complex.exp ((t * (Real.log (x.1 * y.2 : ℕ) - Real.log (y.1 * x.2 : ℕ)) : ℝ) *
          Complex.I) := by
  unfold lam1
  have hl : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Real.log (a * b : ℕ) = Real.log a + Real.log b :=
    fun a b ha hb ↦ by
      push_cast
      exact Real.log_mul (by positivity) (by positivity)
  rw [hl _ _ hx1 hy2, hl _ _ hy1 hx2]
  have e : Complex.exp ((t * (Real.log x.1 + Real.log y.2 - (Real.log y.1 + Real.log x.2)) : ℝ) *
      Complex.I) = Complex.exp ((t * (Real.log x.1 - Real.log x.2) : ℝ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp ((t * (Real.log y.1 - Real.log y.2) : ℝ) * Complex.I)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [e]
  simp only [Nat.cast_mul, map_mul, Complex.conj_conj]
  ring

/-- **Expanding by orthogonality**:
`∑_{ψ mod m} |∑ α λ_{ψ,t}|² = φ(m) ∑_{x, y} 1[(a₂b₁, m) = 1, a₁b₂ ≡ a₂b₁] α_x \bar α_y
(a₁b₂/(a₂b₁))^{it}`. -/
theorem sum_norm_sq_lam1 {m : ℕ} [NeZero m] (N t : ℝ) (α : ℕ × ℕ → ℂ) :
    ((∑ ψ : DirichletCharacter ℂ m, ‖∑ x ∈ pairs N, α x * lam1 ψ t x‖ ^ 2 : ℝ) : ℂ) =
      (m.totient : ℂ) * ∑ x ∈ pairs N, ∑ y ∈ pairs N,
        if Nat.Coprime (y.1 * x.2) m ∧ ((x.1 * y.2 : ℕ) : ZMod m) = (y.1 * x.2 : ℕ) then
          α x * (starRingEnd ℂ) (α y) *
            Complex.exp ((t * (Real.log (x.1 * y.2 : ℕ) - Real.log (y.1 * x.2 : ℕ)) : ℝ) *
              Complex.I)
        else 0 := by
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum, map_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y hy ↦ ?_
  obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
  have e : ∀ ψ : DirichletCharacter ℂ m,
      α x * lam1 ψ t x * ((starRingEnd ℂ) (α y) * (starRingEnd ℂ) (lam1 ψ t y)) =
        (α x * (starRingEnd ℂ) (α y) *
          Complex.exp ((t * (Real.log (x.1 * y.2 : ℕ) - Real.log (y.1 * x.2 : ℕ)) : ℝ) *
            Complex.I)) * (ψ (x.1 * y.2 : ℕ) * (starRingEnd ℂ) (ψ (y.1 * x.2 : ℕ))) := by
    intro ψ
    have := lam1_mul_conj ψ t hx1 hx2 hy1 hy2
    calc α x * lam1 ψ t x * ((starRingEnd ℂ) (α y) * (starRingEnd ℂ) (lam1 ψ t y))
        = α x * (starRingEnd ℂ) (α y) * (lam1 ψ t x * (starRingEnd ℂ) (lam1 ψ t y)) := by ring
      _ = _ := by rw [this]; ring
  simp_rw [e]
  rw [← mul_sum]
  rw [sum_char_mul_conj (m := m) (x.1 * y.2) (y.1 * x.2)]
  split_ifs <;> ring

/-- On coprime pairs, `a₁b₂ = a₂b₁` forces `(a₁, b₁) = (a₂, b₂)`. -/
theorem eq_of_mul_eq {x y : ℕ × ℕ} (hx : Nat.Coprime x.1 x.2) (hy : Nat.Coprime y.1 y.2)
    (h : x.1 * y.2 = y.1 * x.2) : x = y := by
  have h1 : x.1 ∣ y.1 := hx.dvd_of_dvd_mul_right ⟨y.2, by rw [h, mul_comm]⟩
  have h2 : y.1 ∣ x.1 := hy.dvd_of_dvd_mul_right ⟨x.2, by rw [← h, mul_comm]⟩
  have ha : x.1 = y.1 := Nat.dvd_antisymm h1 h2
  have h3 : x.2 ∣ y.2 := hx.symm.dvd_of_dvd_mul_left ⟨y.1, by rw [h, mul_comm]⟩
  have h4 : y.2 ∣ x.2 := hy.symm.dvd_of_dvd_mul_left ⟨x.1, by rw [← h, mul_comm]⟩
  exact Prod.ext ha (Nat.dvd_antisymm h3 h4)

theorem coprime_of_mem_pairs {N : ℝ} {x : ℕ × ℕ} (hx : x ∈ pairs N) : Nat.Coprime x.1 x.2 := by
  unfold pairs at hx
  exact (mem_filter.1 hx).2.1

open scoped Classical in
/-- **The diagonal** `a₁b₂ = a₂b₁` of the orthogonality expansion is `x = y`, and contributes
`φ(m) ∑_{(ab, m) = 1} |α_{a,b}|²`. -/
theorem sum_norm_sq_lam1_diag {m : ℕ} (N t : ℝ) (α : ℕ × ℕ → ℂ) :
    ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      (if x.1 * y.2 = y.1 * x.2 then
        (if Nat.Coprime (y.1 * x.2) m ∧ ((x.1 * y.2 : ℕ) : ZMod m) = (y.1 * x.2 : ℕ) then
          α x * (starRingEnd ℂ) (α y) *
            Complex.exp ((t * (Real.log (x.1 * y.2 : ℕ) - Real.log (y.1 * x.2 : ℕ)) : ℝ) *
              Complex.I)
        else 0) else 0) =
      ∑ x ∈ pairs N, if Nat.Coprime (x.1 * x.2) m then ((‖α x‖ ^ 2 : ℝ) : ℂ) else 0 := by
  refine sum_congr rfl fun x hx ↦ ?_
  rw [sum_eq_single x]
  · rw [if_pos (by ring)]
    have e : x.2 * x.1 = x.1 * x.2 := mul_comm _ _
    simp only [e, and_true, sub_self, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one, Complex.mul_conj', Complex.ofReal_pow]
  · intro y hy hyx
    rw [if_neg]
    intro h
    exact hyx (eq_of_mul_eq (coprime_of_mem_pairs hx) (coprime_of_mem_pairs hy) h).symm
  · intro h; exact absurd hx h

end Young.Hybrid
