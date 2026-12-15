/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Delta2

/-!
# Young's Lemma 5.4: removing the coprimality `(a₁b₁, a₂b₂) = 1`

For coefficients `γ⁽¹⁾, γ⁽²⁾` on the pairs of size `M`, Young's Lemma 5.4 bounds

`S_γ = ∫ ∑_q ∑*_χ ∑_θ |∑_{(a₁b₁, a₂b₂) = 1} γ⁽¹⁾_{a₁,b₁} γ⁽²⁾_{a₂,b₂} λ_{χθ,t}(a₁, b₁) \bar{λ_{χθ,t}(a₂, b₂)}| dt`

by `Δ(Q, k, T, M)` times the norms of the `γ⁽ⁱ⁾`. Young's proof: detect `(a₁b₁, a₂b₂) = 1` by
Möbius inversion, so the sum factors as `∑_e μ(e) A₁(e) \bar{A₂(e)}`, and use
`|A₁ A₂| ≤ (|A₁|² + |A₂|²)/2`. We use a single Möbius variable `e ∣ (a₁b₁, a₂b₂)` (Young uses four);
the loss is the divisor function, which the divisor bound makes `≪ M^ε`.

`lemma54`: `S_γ ≤ (D/2) ∑_{(a,b)} τ(ab) (|γ⁽¹⁾_{a,b}|² + |γ⁽²⁾_{a,b}|²)` when `Δ_Θ(Q, k, T, M) ≤ D`,
for every selection `Θ`. We use the dyadic range `T/2 ≤ |t| ≤ T` of our norms (Young prints
`[-T, T]` here, a harmless mismatch: cover `[-T, T]` dyadically).
-/

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Young.Hybrid

theorem sum_moebius_divisors_eq (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℂ) = if n = 1 then 1 else 0 := by
  have := congrArg (fun f : ArithmeticFunction ℂ ↦ f n) (coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at this
  rw [← this, Nat.sum_divisorsAntidiagonal (fun a b ↦ ((μ : ArithmeticFunction ℂ) a) *
    ((ζ : ArithmeticFunction ℂ) b))]
  refine sum_congr rfl fun d hd ↦ ?_
  have h0 : n / d ≠ 0 := by
    have := Nat.mem_divisors.1 hd
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero this.2) this.1)
      (Nat.pos_of_mem_divisors hd)).ne'
  simp [h0]

open scoped Classical in
/-- Möbius detection of `(m, n) = 1`, with `e` running over `0 ≤ e ≤ B`, `1 ≤ m ≤ B`. -/
theorem coprime_indicator {m n B : ℕ} (hm : 1 ≤ m) (hmB : m ≤ B) :
    ∑ e ∈ range (B + 1), (μ e : ℂ) * ((if e ∣ m then 1 else 0) * (if e ∣ n then 1 else 0)) =
      if Nat.Coprime m n then 1 else 0 := by
  have hg : Nat.gcd m n ≠ 0 := Nat.gcd_ne_zero_left (by omega)
  have hs : (range (B + 1)).filter (fun e ↦ e ∣ m ∧ e ∣ n) = (Nat.gcd m n).divisors := by
    ext e
    rw [mem_filter, mem_range, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, hg⟩
    · rintro ⟨h, -⟩
      refine ⟨?_, h⟩
      have := Nat.le_of_dvd (by omega) h.1
      omega
  calc ∑ e ∈ range (B + 1), (μ e : ℂ) * ((if e ∣ m then 1 else 0) * (if e ∣ n then 1 else 0))
      = ∑ e ∈ range (B + 1), if e ∣ m ∧ e ∣ n then (μ e : ℂ) else 0 :=
        sum_congr rfl fun e _ ↦ by split_ifs <;> simp_all
    _ = ∑ e ∈ (Nat.gcd m n).divisors, (μ e : ℂ) := by rw [← sum_filter, hs]
    _ = _ := by
        rw [sum_moebius_divisors_eq]

theorem mem_pairs_le_floor {M : ℝ} {x : ℕ × ℕ} (hx : x ∈ pairs M) :
    1 ≤ x.1 * x.2 ∧ x.1 * x.2 ≤ ⌊M⌋₊ := by
  obtain ⟨ha, hb, hab⟩ := mem_pairs hx
  refine ⟨Nat.one_le_iff_ne_zero.2 (by positivity), Nat.le_floor ?_⟩
  push_cast; exact hab

open scoped Classical in
/-- The bilinear form with the coprimality condition, for a kernel `L`. -/
noncomputable def bilin (M : ℝ) (γ₁ γ₂ L : ℕ × ℕ → ℂ) : ℂ :=
  ∑ x ∈ pairs M, ∑ y ∈ pairs M,
    if Nat.Coprime (x.1 * x.2) (y.1 * y.2) then γ₁ x * γ₂ y * (L x * (starRingEnd ℂ) (L y))
    else 0

/-- **Möbius inversion (5.24).** -/
theorem bilin_eq (M : ℝ) (γ₁ γ₂ L : ℕ × ℕ → ℂ) :
    bilin M γ₁ γ₂ L = ∑ e ∈ range (⌊M⌋₊ + 1), (μ e : ℂ) *
      ((∑ x ∈ pairs M, divCoeff e γ₁ x * L x) *
        ∑ y ∈ pairs M, divCoeff e γ₂ y * (starRingEnd ℂ) (L y)) := by
  classical
  simp_rw [sum_mul_sum, mul_sum]
  rw [sum_comm]
  unfold bilin
  refine sum_congr rfl fun x hx ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy ↦ ?_
  obtain ⟨hm1, hmB⟩ := mem_pairs_le_floor hx
  calc (if Nat.Coprime (x.1 * x.2) (y.1 * y.2) then γ₁ x * γ₂ y * (L x * (starRingEnd ℂ) (L y))
        else 0)
      = (∑ e ∈ range (⌊M⌋₊ + 1), (μ e : ℂ) * ((if e ∣ x.1 * x.2 then 1 else 0) *
          (if e ∣ y.1 * y.2 then 1 else 0))) *
          (γ₁ x * γ₂ y * (L x * (starRingEnd ℂ) (L y))) := by
        rw [coprime_indicator hm1 hmB]
        split_ifs <;> simp
    _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl fun e _ ↦ ?_
        unfold divCoeff
        split_ifs <;> ring

theorem divCoeff_conj (e : ℕ) (γ : ℕ × ℕ → ℂ) (y : ℕ × ℕ) :
    divCoeff e (fun y ↦ (starRingEnd ℂ) (γ y)) y = (starRingEnd ℂ) (divCoeff e γ y) := by
  unfold divCoeff
  split_ifs <;> simp

/-- The pointwise bound `|∑_e μ(e) A₁ \bar A₂| ≤ ∑_e (|A₁|² + |A₂|²)/2`. -/
theorem norm_bilin_le (M : ℝ) (γ₁ γ₂ L : ℕ × ℕ → ℂ) :
    ‖bilin M γ₁ γ₂ L‖ ≤ ∑ e ∈ range (⌊M⌋₊ + 1),
      (‖∑ x ∈ pairs M, divCoeff e γ₁ x * L x‖ ^ 2 +
        ‖∑ x ∈ pairs M, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x * L x‖ ^ 2) / 2 := by
  rw [bilin_eq]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e _ ↦ ?_)
  set A := ∑ x ∈ pairs M, divCoeff e γ₁ x * L x
  have hB : ‖∑ y ∈ pairs M, divCoeff e γ₂ y * (starRingEnd ℂ) (L y)‖ =
      ‖∑ x ∈ pairs M, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x * L x‖ := by
    rw [← Complex.norm_conj, map_sum]
    congr 1
    refine sum_congr rfl fun y _ ↦ ?_
    rw [map_mul, Complex.conj_conj, divCoeff_conj]
  have hμ : ‖(μ e : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_moebius_le_one
  rw [norm_mul, norm_mul, hB]
  set u := ‖A‖
  set v := ‖∑ x ∈ pairs M, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x * L x‖
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  have h2 : u * v ≤ (u ^ 2 + v ^ 2) / 2 := by nlinarith [sq_nonneg (u - v)]
  calc ‖(μ e : ℂ)‖ * (u * v) ≤ 1 * (u * v) :=
        mul_le_mul_of_nonneg_right hμ (mul_nonneg hu hv)
    _ ≤ _ := by rw [one_mul]; exact h2

open scoped Classical in
/-- The integrand of Young's `S_γ`. -/
noncomputable def bilinG (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (M : ℝ) (γ₁ γ₂ : ℕ × ℕ → ℂ) (t : ℝ) :
    ℝ :=
  ∑ q ∈ moduli Q k, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∑ θ : DirichletCharacter ℂ k, ‖bilin M γ₁ γ₂ (lamΘ Θ χ θ t)‖

/-- Young's `S_γ(Q, k, T, M)`, with the characters `θ` selected by `Θ`. -/
noncomputable def bilinSum (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (T M : ℝ) (γ₁ γ₂ : ℕ × ℕ → ℂ) : ℝ :=
  ∫ t in dyadic T, bilinG Θ Q k M γ₁ γ₂ t

variable {Θ : ThetaSel}

theorem bilinG_le (Q : ℝ) (k : ℕ) (M : ℝ) (γ₁ γ₂ : ℕ × ℕ → ℂ) (t : ℝ) :
    bilinG Θ Q k M γ₁ γ₂ t ≤ ∑ e ∈ range (⌊M⌋₊ + 1),
      (famG Θ Q k M (divCoeff e γ₁) t +
        famG Θ Q k M (divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y))) t) / 2 := by
  classical
  unfold bilinG famG
  calc _ ≤ ∑ q ∈ moduli Q k, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∑ θ : DirichletCharacter ℂ k, ∑ e ∈ range (⌊M⌋₊ + 1),
          (‖∑ x ∈ pairs M, divCoeff e γ₁ x * lamΘ Θ χ θ t x‖ ^ 2 +
            ‖∑ x ∈ pairs M, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x *
              lamΘ Θ χ θ t x‖ ^ 2) / 2 :=
        sum_le_sum fun q _ ↦ sum_le_sum fun χ _ ↦ sum_le_sum fun θ _ ↦ norm_bilin_le _ _ _ _
    _ = ∑ e ∈ range (⌊M⌋₊ + 1), ∑ q ∈ moduli Q k,
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∑ θ : DirichletCharacter ℂ k,
          (‖∑ x ∈ pairs M, divCoeff e γ₁ x * lamΘ Θ χ θ t x‖ ^ 2 +
            ‖∑ x ∈ pairs M, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x *
              lamΘ Θ χ θ t x‖ ^ 2) / 2 := by
        exact (sum_congr rfl fun q _ ↦ (sum_congr rfl fun χ _ ↦ sum_comm).trans sum_comm).trans
          sum_comm
    _ = _ := by
        refine sum_congr rfl fun e _ ↦ ?_
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun χ _ ↦ ?_
        rw [← sum_add_distrib, sum_div]

theorem sum_norm_divCoeff_eq {M : ℝ} (γ : ℕ × ℕ → ℂ) :
    ∑ e ∈ range (⌊M⌋₊ + 1), ∑ x ∈ pairs M, ‖divCoeff e γ x‖ ^ 2 =
      ∑ x ∈ pairs M, (#(x.1 * x.2).divisors : ℝ) * ‖γ x‖ ^ 2 := by
  classical
  rw [sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hm1, hmB⟩ := mem_pairs_le_floor hx
  have hs : (range (⌊M⌋₊ + 1)).filter (fun e ↦ e ∣ x.1 * x.2) = (x.1 * x.2).divisors := by
    ext e
    rw [mem_filter, mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, -⟩
      have := Nat.le_of_dvd (by omega) h
      exact ⟨by omega, h⟩
  calc ∑ e ∈ range (⌊M⌋₊ + 1), ‖divCoeff e γ x‖ ^ 2
      = ∑ e ∈ range (⌊M⌋₊ + 1), if e ∣ x.1 * x.2 then ‖γ x‖ ^ 2 else 0 :=
        sum_congr rfl fun e _ ↦ by unfold divCoeff; split_ifs <;> simp
    _ = _ := by rw [← sum_filter, hs, sum_const, nsmul_eq_mul]

/-- **Young's Lemma 5.4.** If `Δ_Θ(Q, k, T, M) ≤ D` then
`S_γ ≤ (D/2) ∑_{(a,b)} τ(ab) (|γ⁽¹⁾_{a,b}|² + |γ⁽²⁾_{a,b}|²)`. -/
theorem lemma54 {Q T M D : ℝ} {k : ℕ} (h : YoungBound Θ Q k T M D)
    (γ₁ γ₂ : ℕ × ℕ → ℂ) :
    bilinSum Θ Q k T M γ₁ γ₂ ≤
      D / 2 * ∑ x ∈ pairs M, (#(x.1 * x.2).divisors : ℝ) * (‖γ₁ x‖ ^ 2 + ‖γ₂ x‖ ^ 2) := by
  set γ₂' : ℕ × ℕ → ℂ := fun y ↦ (starRingEnd ℂ) (γ₂ y)
  have hI : ∀ β : ℕ × ℕ → ℂ, Integrable (famG Θ Q k M β) (volume.restrict (dyadic T)) :=
    fun β ↦ integrableOn_dyadic (continuous_famG _ _ _ β) T
  have hJ : ∀ e, Integrable (fun t ↦ (famG Θ Q k M (divCoeff e γ₁) t +
      famG Θ Q k M (divCoeff e γ₂') t) / 2) (volume.restrict (dyadic T)) :=
    fun e ↦ ((hI _).add (hI _)).div_const 2
  have step1 : bilinSum Θ Q k T M γ₁ γ₂ ≤ ∑ e ∈ range (⌊M⌋₊ + 1),
      (youngSum Θ Q k T M (divCoeff e γ₁) + youngSum Θ Q k T M (divCoeff e γ₂')) / 2 := by
    unfold bilinSum
    have e1 : ∑ e ∈ range (⌊M⌋₊ + 1),
        (youngSum Θ Q k T M (divCoeff e γ₁) + youngSum Θ Q k T M (divCoeff e γ₂')) / 2 =
        ∫ t in dyadic T, ∑ e ∈ range (⌊M⌋₊ + 1),
          (famG Θ Q k M (divCoeff e γ₁) t + famG Θ Q k M (divCoeff e γ₂') t) / 2 := by
      rw [integral_finsetSum _ fun e _ ↦ hJ e]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [integral_div, integral_add (hI _) (hI _)]
      rfl
    rw [e1]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t ↦ ?_)
      (integrable_finsetSum _ fun e _ ↦ hJ e) (Filter.Eventually.of_forall fun t ↦ ?_)
    · unfold bilinG; positivity
    · exact bilinG_le Q k M γ₁ γ₂ t
  have hn : ∀ x, ‖γ₂' x‖ = ‖γ₂ x‖ := fun x ↦ Complex.norm_conj _
  have step2 : ∑ e ∈ range (⌊M⌋₊ + 1),
      (youngSum Θ Q k T M (divCoeff e γ₁) + youngSum Θ Q k T M (divCoeff e γ₂')) / 2 ≤
      ∑ e ∈ range (⌊M⌋₊ + 1), D / 2 * (∑ x ∈ pairs M, ‖divCoeff e γ₁ x‖ ^ 2 +
        ∑ x ∈ pairs M, ‖divCoeff e γ₂' x‖ ^ 2) := by
    refine sum_le_sum fun e _ ↦ ?_
    have := add_le_add (h (divCoeff e γ₁)) (h (divCoeff e γ₂'))
    linarith
  refine step1.trans (step2.trans (le_of_eq ?_))
  rw [← mul_sum, sum_add_distrib, sum_norm_divCoeff_eq, sum_norm_divCoeff_eq, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [hn]
  ring

/-- **Young's Lemma 5.4**, `≪_ε` form: `S_γ ≤ C_ε M^ε Δ_Θ(Q, k, T, M) (‖γ⁽¹⁾‖² + ‖γ⁽²⁾‖²)`. -/
theorem lemma54' {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ {Q T M D : ℝ} {k : ℕ}, 0 ≤ D →
    YoungBound Θ Q k T M D → ∀ γ₁ γ₂ : ℕ × ℕ → ℂ,
      bilinSum Θ Q k T M γ₁ γ₂ ≤ C * M ^ ε * D *
        (∑ x ∈ pairs M, ‖γ₁ x‖ ^ 2 + ∑ x ∈ pairs M, ‖γ₂ x‖ ^ 2) := by
  obtain ⟨Cτ, hCτ, hτ⟩ := card_divisors_le_rpow hε
  refine ⟨Cτ, by linarith, fun {Q T M D k} hD h γ₁ γ₂ ↦ (lemma54 h γ₁ γ₂).trans ?_⟩
  rw [← sum_add_distrib, mul_sum, mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨ha, hb, hab⟩ := mem_pairs hx
  have hn : x.1 * x.2 ≠ 0 := by positivity
  have h1 := hτ _ hn
  have h2 : ((x.1 * x.2 : ℕ) : ℝ) ^ ε ≤ M ^ ε :=
    Real.rpow_le_rpow (by positivity) (by push_cast; exact hab) hε.le
  have h3 : 0 ≤ ‖γ₁ x‖ ^ 2 + ‖γ₂ x‖ ^ 2 := by positivity
  have hM : 0 ≤ M ^ ε := by
    have : (1 : ℝ) ≤ (x.1 * x.2 : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    exact Real.rpow_nonneg (by push_cast at this ⊢; linarith) ε
  calc D / 2 * ((#(x.1 * x.2).divisors : ℝ) * (‖γ₁ x‖ ^ 2 + ‖γ₂ x‖ ^ 2))
      ≤ D / 2 * ((Cτ * M ^ ε) * (‖γ₁ x‖ ^ 2 + ‖γ₂ x‖ ^ 2)) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
    _ ≤ Cτ * M ^ ε * D * (‖γ₁ x‖ ^ 2 + ‖γ₂ x‖ ^ 2) := by
        have : 0 ≤ Cτ * M ^ ε * D * (‖γ₁ x‖ ^ 2 + ‖γ₂ x‖ ^ 2) := by positivity
        nlinarith

end Young.Hybrid
