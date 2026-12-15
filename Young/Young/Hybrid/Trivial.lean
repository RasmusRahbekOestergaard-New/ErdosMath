/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Statement

/-!
# Young's trivial bound (1.5)

`Δ(Q, k, T, N) ≤ 6200 (1 + log N)(1 + log T)(Q²kT√N + N)` (`trivial_bound`).

Split the pairs `(a, b)` according to `b ≤ √N` or `b > √N` (then `a < √N`). In the first part,
`∑_{a,b} α_{a,b} λ(a, b) = ∑_{b ≤ √N} \bar{ψ(b)} b^{−it} ∑_{a ≤ N/b} α_{a,b} ψ(a) a^{it}`; Cauchy–Schwarz
with weights `1/b`, `b` and the hybrid large sieve (`hybridLargeSieve`) for each inner sum, of
length `N/b`, give `(∑_{b ≤ √N} 1/b) ∑_b b (Q²kT + N/b) ∑_a |α_{a,b}|²`. The second part is the same
with `a` and `b` exchanged (and `α` conjugated).
-/

open Finset MeasureTheory

namespace Young.Hybrid

variable {Q k : ℕ}

theorem famSum_sum {ι : Type*} (s : Finset ι)
    (f : ι → (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ) :
    famSum Q k (fun q χ θ ↦ ∑ i ∈ s, f i q χ θ) = ∑ i ∈ s, famSum Q k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [famSum]
  | insert j s hj ih =>
    simp_rw [sum_insert hj]
    rw [famSum_add, ih]

/-- The hybrid large sieve with `n^{it}` written as `e^{i t log n}`. -/
theorem hybridLargeSieve' (hQ : 1 ≤ Q) (hk : 1 ≤ k) (N : ℕ) (c : ℕ → ℂ) {T : ℝ} (hT : 1 ≤ T) :
    famSum Q k (fun q χ θ ↦ ∫ t in -T..T,
        ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * Complex.exp ((t * Real.log n : ℝ) * Complex.I)‖ ^ 2) ≤
      3100 * (1 + Real.log T) * ((Q : ℝ) ^ 2 * k * T + N) * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by
  refine le_trans (le_of_eq ?_) (hybridLargeSieve hQ hk N c hT)
  unfold famSum
  refine sum_congr rfl fun q _ ↦ ?_
  congr 1
  refine sum_congr rfl fun χ _ ↦ sum_congr rfl fun θ _ ↦ ?_
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 2
  refine sum_congr rfl fun n hn ↦ ?_
  rw [natCast_cpow_eq (mem_Icc.1 hn).1]

/-- Weighted Cauchy–Schwarz: `|∑_{b ≤ B} c_b x_b|² ≤ (∑_{b ≤ B} 1/b) ∑_{b ≤ B} b |x_b|²` when
`|c_b| ≤ 1`. -/
theorem norm_sum_sq_le_weighted (B : ℕ) (c x : ℕ → ℂ) (hc : ∀ b, ‖c b‖ ≤ 1) :
    ‖∑ b ∈ Icc 1 B, c b * x b‖ ^ 2 ≤
      (∑ b ∈ Icc 1 B, (1 / (b : ℝ))) * ∑ b ∈ Icc 1 B, (b : ℝ) * ‖x b‖ ^ 2 := by
  have h1 : ‖∑ b ∈ Icc 1 B, c b * x b‖ ≤ ∑ b ∈ Icc 1 B, ‖x b‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun b _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc b)
  have h2 : (∑ b ∈ Icc 1 B, ‖x b‖) ^ 2 ≤
      (∑ b ∈ Icc 1 B, (1 / Real.sqrt b) ^ 2) * ∑ b ∈ Icc 1 B, (Real.sqrt b * ‖x b‖) ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq (Icc 1 B) (fun b : ℕ ↦ 1 / Real.sqrt b)
      (fun b ↦ Real.sqrt b * ‖x b‖)
    refine le_trans (le_of_eq ?_) this
    congr 1
    refine sum_congr rfl fun b hb ↦ ?_
    have : (0 : ℝ) < Real.sqrt b := Real.sqrt_pos.2 (by exact_mod_cast (mem_Icc.1 hb).1)
    field_simp
  have h3 : ∀ b ∈ Icc 1 B, (1 / Real.sqrt (b : ℝ)) ^ 2 = 1 / (b : ℝ) := fun b _ ↦ by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_pow]
  have h4 : ∀ b ∈ Icc 1 B, (Real.sqrt (b : ℝ) * ‖x b‖) ^ 2 = (b : ℝ) * ‖x b‖ ^ 2 := fun b _ ↦ by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [sum_congr rfl h3, sum_congr rfl h4] at h2
  calc ‖∑ b ∈ Icc 1 B, c b * x b‖ ^ 2 ≤ (∑ b ∈ Icc 1 B, ‖x b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

theorem sum_inv_le_one_add_log (B : ℕ) :
    ∑ b ∈ Icc 1 B, (1 / (b : ℝ)) ≤ 1 + Real.log B := by
  have := harmonic_le_one_add_log B
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
  simpa only [one_div] using this

/-- Reorganising a sum over pairs `(a, b)` with `b ≤ B` and `a ≤ L(b)`. -/
theorem sum_pairs_eq_sum_sum {β : Type*} [AddCommMonoid β] (P : Finset (ℕ × ℕ)) (B : ℕ)
    (L : ℕ → ℕ) (hP : ∀ p ∈ P, (1 ≤ p.1 ∧ p.1 ≤ L p.2) ∧ (1 ≤ p.2 ∧ p.2 ≤ B))
    (f : ℕ × ℕ → β) :
    ∑ p ∈ P, f p = ∑ b ∈ Icc 1 B, ∑ a ∈ Icc 1 (L b), if (a, b) ∈ P then f (a, b) else 0 := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) (t := Icc 1 B)
    (fun p hp ↦ mem_Icc.2 (hP p hp).2)]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← sum_filter]
  refine sum_nbij' (fun p ↦ p.1) (fun a ↦ (a, b)) (fun p hp ↦ ?_) (fun a ha ↦ ?_)
    (fun p hp ↦ ?_) (fun a _ ↦ rfl) (fun p hp ↦ ?_)
  · rw [mem_filter] at hp ⊢
    obtain ⟨hpP, hpb⟩ := hp
    refine ⟨mem_Icc.2 ⟨(hP p hpP).1.1, hpb ▸ (hP p hpP).1.2⟩, ?_⟩
    rw [← hpb]; exact hpP
  · rw [mem_filter] at ha ⊢
    exact ⟨ha.2, rfl⟩
  · rw [mem_filter] at hp
    simp only [← hp.2]
  · rw [mem_filter] at hp
    simp only [← hp.2]

theorem sum_pairs_eq_sum_sum' {β : Type*} [AddCommMonoid β] (P : Finset (ℕ × ℕ)) (B : ℕ)
    (L : ℕ → ℕ) (hP : ∀ p ∈ P, (1 ≤ p.2 ∧ p.2 ≤ L p.1) ∧ (1 ≤ p.1 ∧ p.1 ≤ B))
    (f : ℕ × ℕ → β) :
    ∑ p ∈ P, f p = ∑ a ∈ Icc 1 B, ∑ b ∈ Icc 1 (L a), if (a, b) ∈ P then f (a, b) else 0 := by
  classical
  have h := sum_pairs_eq_sum_sum (P.map (Equiv.prodComm ℕ ℕ).toEmbedding) B L
    (fun p hp ↦ by
      obtain ⟨p', hp', rfl⟩ := mem_map.1 hp
      exact hP p' hp') (fun p ↦ f p.swap)
  rw [sum_map] at h
  simp only [Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.swap_swap] at h
  rw [h]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  have : (b, a) ∈ P.map (Equiv.prodComm ℕ ℕ).toEmbedding ↔ (a, b) ∈ P := by
    simp [Equiv.prodComm_apply]
  simp only [this, Prod.swap_prod_mk]

/-! ### The pointwise split -/

/-- `e(t, n) = e^{i t log n} = n^{it}`. -/
noncomputable def eit (t : ℝ) (n : ℕ) : ℂ := Complex.exp ((t * Real.log n : ℝ) * Complex.I)

theorem norm_eit (t : ℝ) (n : ℕ) : ‖eit t n‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem lam_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k) (t : ℝ)
    (a b : ℕ) :
    lam χ θ t (a, b) = (χ a * θ a * eit t a) * (starRingEnd ℂ) (χ b * θ b * eit t b) := by
  unfold lam eit
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  have : Complex.exp ((t * (Real.log a - Real.log b) : ℝ) * Complex.I) =
      Complex.exp ((t * Real.log a : ℝ) * Complex.I) *
        Complex.exp ((t * Real.log b : ℝ) * -Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]; ring

theorem norm_char_mul_le {q : ℕ} (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k)
    (t : ℝ) (n : ℕ) : ‖χ n * θ n * eit t n‖ ≤ 1 := by
  rw [norm_mul, norm_mul, norm_eit, mul_one]
  exact (mul_le_mul (DirichletCharacter.norm_le_one χ _) (DirichletCharacter.norm_le_one θ _)
    (norm_nonneg _) zero_le_one).trans (by norm_num)

/-- The two halves of `pairs N`: `b ≤ √N` and `b > √N`. -/
noncomputable def pairsLo (N : ℝ) : Finset (ℕ × ℕ) :=
  (pairs N).filter fun p ↦ ((p.2 : ℕ) : ℝ) ^ 2 ≤ N

noncomputable def pairsHi (N : ℝ) : Finset (ℕ × ℕ) :=
  (pairs N).filter fun p ↦ ¬ ((p.2 : ℕ) : ℝ) ^ 2 ≤ N

theorem mem_pairs {N : ℝ} {p : ℕ × ℕ} (hp : p ∈ pairs N) :
    1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 : ℝ) * p.2 ≤ N := by
  unfold pairs at hp
  rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hp
  refine ⟨hp.1.1.1, hp.1.2.1, ?_⟩
  have := hp.2.2.2; push_cast at this; exact this

theorem pairsLo_bounds {N : ℝ} : ∀ p ∈ pairsLo N,
    (1 ≤ p.1 ∧ p.1 ≤ ⌊N / p.2⌋₊) ∧ (1 ≤ p.2 ∧ p.2 ≤ ⌊Real.sqrt N⌋₊) := by
  intro p hp
  unfold pairsLo at hp
  rw [mem_filter] at hp
  obtain ⟨h1, h2, h3⟩ := mem_pairs hp.1
  have hb : (0 : ℝ) < p.2 := by exact_mod_cast h2
  refine ⟨⟨h1, Nat.le_floor ?_⟩, ⟨h2, Nat.le_floor ?_⟩⟩
  · rw [le_div_iff₀ hb]; exact h3
  · exact Real.le_sqrt_of_sq_le hp.2

theorem pairsHi_bounds {N : ℝ} : ∀ p ∈ pairsHi N,
    (1 ≤ p.2 ∧ p.2 ≤ ⌊N / p.1⌋₊) ∧ (1 ≤ p.1 ∧ p.1 ≤ ⌊Real.sqrt N⌋₊) := by
  intro p hp
  unfold pairsHi at hp
  rw [mem_filter] at hp
  obtain ⟨h1, h2, h3⟩ := mem_pairs hp.1
  have ha : (0 : ℝ) < p.1 := by exact_mod_cast h1
  have hb : (0 : ℝ) < p.2 := by exact_mod_cast h2
  refine ⟨⟨h2, Nat.le_floor ?_⟩, ⟨h1, Nat.le_floor ?_⟩⟩
  · rw [le_div_iff₀ ha]; linarith
  · apply Real.le_sqrt_of_sq_le
    have h4 := not_le.1 hp.2
    by_contra h5
    push Not at h5
    have h6 : (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 ≤ N ^ 2 := by
      have := mul_le_mul h3 h3 (by positivity) (le_trans (by positivity) h3)
      nlinarith
    nlinarith

open scoped Classical in
/-- Pointwise: `|∑_{(a,b)} α_{a,b} λ(a,b)|² ≤ 2H ∑_{b ≤ B} b |∑_{a ≤ N/b} β_b(a) ψ(a) a^{it}|²
+ 2H ∑_{a ≤ B} a |∑_{b ≤ N/a} γ_a(b) ψ(b) b^{it}|²`, `B = ⌊√N⌋`, `H = ∑_{b ≤ B} 1/b`. -/
theorem pointwise_trivial {q : ℕ} (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k)
    (t N : ℝ) (α : ℕ × ℕ → ℂ) :
    ‖∑ p ∈ pairs N, α p * lam χ θ t p‖ ^ 2 ≤
      2 * (∑ b ∈ Icc 1 ⌊Real.sqrt N⌋₊, (1 / (b : ℝ))) * ∑ b ∈ Icc 1 ⌊Real.sqrt N⌋₊, (b : ℝ) *
          ‖∑ a ∈ Icc 1 ⌊N / b⌋₊, (if (a, b) ∈ pairsLo N then α (a, b) else 0) *
            χ a * θ a * eit t a‖ ^ 2 +
        2 * (∑ b ∈ Icc 1 ⌊Real.sqrt N⌋₊, (1 / (b : ℝ))) * ∑ a ∈ Icc 1 ⌊Real.sqrt N⌋₊, (a : ℝ) *
          ‖∑ b ∈ Icc 1 ⌊N / a⌋₊,
            (if (a, b) ∈ pairsHi N then (starRingEnd ℂ) (α (a, b)) else 0) *
              χ b * θ b * eit t b‖ ^ 2 := by
  set B := ⌊Real.sqrt N⌋₊
  have hsplit : ∑ p ∈ pairs N, α p * lam χ θ t p =
      ∑ p ∈ pairsLo N, α p * lam χ θ t p + ∑ p ∈ pairsHi N, α p * lam χ θ t p := by
    unfold pairsLo pairsHi; rw [sum_filter_add_sum_filter_not]
  have hlo : ∑ p ∈ pairsLo N, α p * lam χ θ t p =
      ∑ b ∈ Icc 1 B, (starRingEnd ℂ) (χ b * θ b * eit t b) *
        ∑ a ∈ Icc 1 ⌊N / b⌋₊, (if (a, b) ∈ pairsLo N then α (a, b) else 0) *
          χ a * θ a * eit t a := by
    rw [sum_pairs_eq_sum_sum _ B (fun b ↦ ⌊N / b⌋₊) pairsLo_bounds]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [lam_eq]
    split_ifs <;> ring
  have hhi : ∑ p ∈ pairsHi N, α p * lam χ θ t p =
      ∑ a ∈ Icc 1 B, (χ a * θ a * eit t a) *
        (starRingEnd ℂ) (∑ b ∈ Icc 1 ⌊N / a⌋₊,
          (if (a, b) ∈ pairsHi N then (starRingEnd ℂ) (α (a, b)) else 0) * χ b * θ b * eit t b) := by
    rw [sum_pairs_eq_sum_sum' _ B (fun a ↦ ⌊N / a⌋₊) pairsHi_bounds]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [lam_eq]
    split_ifs <;> simp only [map_mul, map_zero, Complex.conj_conj] <;> ring
  rw [hsplit]
  refine (norm_add_sq_le' _ _).trans ?_
  have h1 := norm_sum_sq_le_weighted B (fun b ↦ (starRingEnd ℂ) (χ b * θ b * eit t b))
    (fun b ↦ ∑ a ∈ Icc 1 ⌊N / b⌋₊, (if (a, b) ∈ pairsLo N then α (a, b) else 0) *
      χ a * θ a * eit t a) (fun b ↦ by rw [RCLike.norm_conj]; exact norm_char_mul_le χ θ t b)
  have h2 := norm_sum_sq_le_weighted B (fun a ↦ χ a * θ a * eit t a)
    (fun a ↦ (starRingEnd ℂ) (∑ b ∈ Icc 1 ⌊N / a⌋₊,
      (if (a, b) ∈ pairsHi N then (starRingEnd ℂ) (α (a, b)) else 0) * χ b * θ b * eit t b))
    (fun a ↦ norm_char_mul_le χ θ t a)
  simp only [RCLike.norm_conj] at h2
  rw [hlo, hhi]
  nlinarith [h1, h2]

/-! ### The trivial bound -/

theorem setIntegral_Icc_eq_intervalIntegral {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) :
    ∫ t in Set.Icc (-T) T, f t = ∫ t in -T..T, f t := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

open scoped Classical in
/-- **Young's trivial bound (1.5)**:
`Δ(Q, k, T, N) ≤ 6200 (1 + log N)(1 + log T)(Q²kT√N + N)`. -/
theorem trivial_bound_all {Q T N : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hN : 1 ≤ N) (α : ℕ × ℕ → ℂ) :
    youngSumAll Q k T N α ≤
      (6200 * (1 + Real.log N) * (1 + Real.log T) * (Q ^ 2 * k * T * Real.sqrt N + N)) *
        ∑ p ∈ pairs N, ‖α p‖ ^ 2 := by
  set Q' : ℕ := ⌊Q⌋₊ with hQ'
  have hQ'1 : 1 ≤ Q' := Nat.le_floor (by exact_mod_cast hQ)
  have hQ'Q : (Q' : ℝ) ≤ Q := Nat.floor_le (by linarith)
  set B : ℕ := ⌊Real.sqrt N⌋₊ with hB
  set H : ℝ := ∑ b ∈ Icc 1 B, (1 / (b : ℝ)) with hH
  set LT : ℝ := 3100 * (1 + Real.log T) with hLT
  have hH0 : 0 ≤ H := sum_nonneg fun b _ ↦ by positivity
  have hLT0 : 0 ≤ LT := by have := Real.log_nonneg hT; positivity
  set β : ℕ → ℕ → ℂ := fun b a ↦ if (a, b) ∈ pairsLo N then α (a, b) else 0 with hβ
  set γ : ℕ → ℕ → ℂ := fun a b ↦
    if (a, b) ∈ pairsHi N then (starRingEnd ℂ) (α (a, b)) else 0 with hγ
  set I1 : ℕ → (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ → ℝ :=
    fun b q χ θ t ↦ ‖∑ a ∈ Icc 1 ⌊N / b⌋₊, β b a * χ a * θ a * eit t a‖ ^ 2 with hI1
  set I2 : ℕ → (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ → ℝ :=
    fun a q χ θ t ↦ ‖∑ b ∈ Icc 1 ⌊N / a⌋₊, γ a b * χ b * θ b * eit t b‖ ^ 2 with hI2
  have cI1 : ∀ b q χ θ, Continuous (I1 b q χ θ) := by
    intro b q χ θ; simp only [hI1, eit]; fun_prop
  have cI2 : ∀ a q χ θ, Continuous (I2 a q χ θ) := by
    intro a q χ θ; simp only [hI2, eit]; fun_prop
  set G : ℝ → ℝ := fun t ↦ ∑ q ∈ moduli Q k, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∑ θ : DirichletCharacter ℂ k, ‖∑ p ∈ pairs N, α p * lam χ θ t p‖ ^ 2 with hG
  have cG : Continuous G := by simp only [hG, lam]; fun_prop
  set R : ℝ → ℝ := fun t ↦
    2 * H * ∑ b ∈ Icc 1 B, (b : ℝ) * famSum Q' k (fun q χ θ ↦ I1 b q χ θ t) +
      2 * H * ∑ a ∈ Icc 1 B, (a : ℝ) * famSum Q' k (fun q χ θ ↦ I2 a q χ θ t) with hR
  have cR : Continuous R := by
    simp only [hR, famSum]
    refine Continuous.add (continuous_const.mul (continuous_finsetSum _ fun b _ ↦
      continuous_const.mul (continuous_finsetSum _ fun q _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun χ _ ↦ continuous_finsetSum _ fun θ _ ↦ cI1 b q χ θ))))
      (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
      continuous_const.mul (continuous_finsetSum _ fun q _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun χ _ ↦ continuous_finsetSum _ fun θ _ ↦ cI2 a q χ θ))))
  -- Step A: the dyadic range lies in `[−T, T]`
  have stepA : youngSumAll Q k T N α ≤ ∫ t in Set.Icc (-T) T, G t := by
    refine setIntegral_mono_set cG.integrableOn_Icc
      (Filter.Eventually.of_forall fun t ↦ by positivity) ?_
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    simp only [dyadic, Set.mem_ofPred_eq] at ht
    exact abs_le.1 ht.2
  -- Step B: pointwise
  have hGR : ∀ t, G t ≤ R t := by
    intro t
    calc G t ≤ famSum Q' k (fun q χ θ ↦ ‖∑ p ∈ pairs N, α p * lam χ θ t p‖ ^ 2) := by
          unfold famSum
          refine (sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ ↦ by positivity).trans
            (sum_le_sum fun q hq ↦ ?_)
          · intro q hq
            unfold moduli at hq
            rw [mem_filter, mem_Icc] at hq ⊢
            exact ⟨hq.1, hq.2.2⟩
          · have hq1 : 1 ≤ q := (mem_Icc.1 (mem_filter.1 hq).1).1
            have hφ : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
            have hφ0 : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq1
            exact le_mul_of_one_le_left (by positivity) (by rw [le_div_iff₀ hφ0]; linarith)
      _ ≤ famSum Q' k (fun q χ θ ↦ 2 * H * ∑ b ∈ Icc 1 B, (b : ℝ) * I1 b q χ θ t +
            2 * H * ∑ a ∈ Icc 1 B, (a : ℝ) * I2 a q χ θ t) :=
          famSum_mono fun q χ θ ↦ pointwise_trivial χ θ t N α
      _ = R t := by
          simp only [hR]
          rw [famSum_add, famSum_const_mul, famSum_const_mul, famSum_sum, famSum_sum]
          simp_rw [famSum_const_mul]
  have stepB : ∫ t in Set.Icc (-T) T, G t ≤ ∫ t in Set.Icc (-T) T, R t :=
    setIntegral_mono_on cG.integrableOn_Icc cR.integrableOn_Icc measurableSet_Icc
      fun t _ ↦ hGR t
  -- Step C: integrate term by term and apply the hybrid large sieve
  have hyb1 : ∀ b ∈ Icc 1 B, famSum Q' k (fun q χ θ ↦ ∫ t in Set.Icc (-T) T, I1 b q χ θ t) ≤
      LT * ((Q' : ℝ) ^ 2 * k * T + ⌊N / b⌋₊) * ∑ a ∈ Icc 1 ⌊N / b⌋₊, ‖β b a‖ ^ 2 := by
    intro b _
    simp_rw [setIntegral_Icc_eq_intervalIntegral (by linarith : (0 : ℝ) ≤ T)]
    exact hybridLargeSieve' hQ'1 hk _ (β b) hT
  have hyb2 : ∀ a ∈ Icc 1 B, famSum Q' k (fun q χ θ ↦ ∫ t in Set.Icc (-T) T, I2 a q χ θ t) ≤
      LT * ((Q' : ℝ) ^ 2 * k * T + ⌊N / a⌋₊) * ∑ b ∈ Icc 1 ⌊N / a⌋₊, ‖γ a b‖ ^ 2 := by
    intro a _
    simp_rw [setIntegral_Icc_eq_intervalIntegral (by linarith : (0 : ℝ) ≤ T)]
    exact hybridLargeSieve' hQ'1 hk _ (γ a) hT
  have iI1 : ∀ b q χ θ, Integrable (I1 b q χ θ) (volume.restrict (Set.Icc (-T) T)) :=
    fun b q χ θ ↦ (cI1 b q χ θ).integrableOn_Icc
  have iI2 : ∀ a q χ θ, Integrable (I2 a q χ θ) (volume.restrict (Set.Icc (-T) T)) :=
    fun a q χ θ ↦ (cI2 a q χ θ).integrableOn_Icc
  have iF1 : ∀ b, Integrable (fun t ↦ famSum Q' k (fun q χ θ ↦ I1 b q χ θ t))
      (volume.restrict (Set.Icc (-T) T)) := fun b ↦ integrable_famSum (iI1 b)
  have iF2 : ∀ a, Integrable (fun t ↦ famSum Q' k (fun q χ θ ↦ I2 a q χ θ t))
      (volume.restrict (Set.Icc (-T) T)) := fun a ↦ integrable_famSum (iI2 a)
  have stepC : ∫ t in Set.Icc (-T) T, R t =
      2 * H * ∑ b ∈ Icc 1 B, (b : ℝ) *
          famSum Q' k (fun q χ θ ↦ ∫ t in Set.Icc (-T) T, I1 b q χ θ t) +
        2 * H * ∑ a ∈ Icc 1 B, (a : ℝ) *
          famSum Q' k (fun q χ θ ↦ ∫ t in Set.Icc (-T) T, I2 a q χ θ t) := by
    simp only [hR]
    rw [integral_add ((integrable_finsetSum _ fun b _ ↦ (iF1 b).const_mul _).const_mul _)
      ((integrable_finsetSum _ fun a _ ↦ (iF2 a).const_mul _).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun b _ ↦ (iF1 b).const_mul _,
      integral_finsetSum _ fun a _ ↦ (iF2 a).const_mul _]
    congr 2
    · refine sum_congr rfl fun b _ ↦ ?_
      rw [integral_const_mul, integral_famSum (iI1 b)]
    · refine sum_congr rfl fun a _ ↦ ?_
      rw [integral_const_mul, integral_famSum (iI2 a)]
  -- Step D: the arithmetic
  have hsqrt : (B : ℝ) ≤ Real.sqrt N := Nat.floor_le (Real.sqrt_nonneg N)
  have hb1 : ∀ b ∈ Icc 1 B, (b : ℝ) * ((Q' : ℝ) ^ 2 * k * T + ⌊N / b⌋₊) ≤
      Q ^ 2 * k * T * Real.sqrt N + N := by
    intro b hb
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (mem_Icc.1 hb).1
    have hbB : (b : ℝ) ≤ B := by exact_mod_cast (mem_Icc.1 hb).2
    have h1 : (b : ℝ) * ⌊N / b⌋₊ ≤ N := by
      have := Nat.floor_le (div_nonneg (by linarith : (0 : ℝ) ≤ N) hb0.le)
      rw [le_div_iff₀ hb0] at this; linarith
    have h2 : (Q' : ℝ) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ'Q 2
    have h3 : (b : ℝ) * ((Q' : ℝ) ^ 2 * k * T) ≤ Real.sqrt N * (Q ^ 2 * k * T) := by
      have hkT : (0 : ℝ) ≤ k * T := by positivity
      have := mul_le_mul (hbB.trans hsqrt) (mul_le_mul_of_nonneg_right h2 hkT) (by positivity)
        (Real.sqrt_nonneg N)
      nlinarith
    nlinarith
  have hsumLo : ∑ b ∈ Icc 1 B, ∑ a ∈ Icc 1 ⌊N / b⌋₊, ‖β b a‖ ^ 2 =
      ∑ p ∈ pairsLo N, ‖α p‖ ^ 2 := by
    rw [sum_pairs_eq_sum_sum _ B (fun b ↦ ⌊N / b⌋₊) pairsLo_bounds]
    refine sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ ?_
    simp only [hβ]; split_ifs <;> simp
  have hsumHi : ∑ a ∈ Icc 1 B, ∑ b ∈ Icc 1 ⌊N / a⌋₊, ‖γ a b‖ ^ 2 =
      ∑ p ∈ pairsHi N, ‖α p‖ ^ 2 := by
    rw [sum_pairs_eq_sum_sum' _ B (fun a ↦ ⌊N / a⌋₊) pairsHi_bounds]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    simp only [hγ]; split_ifs <;> simp
  have hsumAll : ∑ p ∈ pairsLo N, ‖α p‖ ^ 2 + ∑ p ∈ pairsHi N, ‖α p‖ ^ 2 =
      ∑ p ∈ pairs N, ‖α p‖ ^ 2 := by
    unfold pairsLo pairsHi; rw [sum_filter_add_sum_filter_not]
  set Y : ℝ := Q ^ 2 * k * T * Real.sqrt N + N with hY
  have hY0 : 0 ≤ Y := by positivity
  have part1 : ∑ b ∈ Icc 1 B, (b : ℝ) *
        famSum Q' k (fun q χ θ ↦ ∫ t in Set.Icc (-T) T, I1 b q χ θ t) ≤
      LT * Y * ∑ p ∈ pairsLo N, ‖α p‖ ^ 2 := by
    rw [← hsumLo, mul_sum]
    refine sum_le_sum fun b hb ↦ ?_
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    calc (b : ℝ) * famSum Q' k (fun q χ θ ↦ ∫ t in Set.Icc (-T) T, I1 b q χ θ t)
        ≤ b * (LT * ((Q' : ℝ) ^ 2 * k * T + ⌊N / b⌋₊) * ∑ a ∈ Icc 1 ⌊N / b⌋₊, ‖β b a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hyb1 b hb) hb0
      _ = LT * (b * ((Q' : ℝ) ^ 2 * k * T + ⌊N / b⌋₊)) *
            ∑ a ∈ Icc 1 ⌊N / b⌋₊, ‖β b a‖ ^ 2 := by ring
      _ ≤ LT * Y * ∑ a ∈ Icc 1 ⌊N / b⌋₊, ‖β b a‖ ^ 2 := by
          gcongr; exact hb1 b hb
  have part2 : ∑ a ∈ Icc 1 B, (a : ℝ) *
        famSum Q' k (fun q χ θ ↦ ∫ t in Set.Icc (-T) T, I2 a q χ θ t) ≤
      LT * Y * ∑ p ∈ pairsHi N, ‖α p‖ ^ 2 := by
    rw [← hsumHi, mul_sum]
    refine sum_le_sum fun a ha ↦ ?_
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) * famSum Q' k (fun q χ θ ↦ ∫ t in Set.Icc (-T) T, I2 a q χ θ t)
        ≤ a * (LT * ((Q' : ℝ) ^ 2 * k * T + ⌊N / a⌋₊) * ∑ b ∈ Icc 1 ⌊N / a⌋₊, ‖γ a b‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hyb2 a ha) ha0
      _ = LT * (a * ((Q' : ℝ) ^ 2 * k * T + ⌊N / a⌋₊)) *
            ∑ b ∈ Icc 1 ⌊N / a⌋₊, ‖γ a b‖ ^ 2 := by ring
      _ ≤ LT * Y * ∑ b ∈ Icc 1 ⌊N / a⌋₊, ‖γ a b‖ ^ 2 := by
          gcongr; exact hb1 a ha
  have hHlog : H ≤ 1 + Real.log N := by
    refine (sum_inv_le_one_add_log B).trans ?_
    rcases Nat.eq_zero_or_pos B with h0 | hpos
    · rw [h0]; simp; exact Real.log_nonneg hN
    · have hBN : (B : ℝ) ≤ N := hsqrt.trans (by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith)
      have := Real.log_le_log (by exact_mod_cast hpos) hBN
      linarith
  have hS0 : 0 ≤ ∑ p ∈ pairsLo N, ‖α p‖ ^ 2 := by positivity
  have hS1 : 0 ≤ ∑ p ∈ pairsHi N, ‖α p‖ ^ 2 := by positivity
  calc youngSumAll Q k T N α ≤ ∫ t in Set.Icc (-T) T, R t := stepA.trans stepB
    _ ≤ 2 * H * (LT * Y * ∑ p ∈ pairsLo N, ‖α p‖ ^ 2) +
          2 * H * (LT * Y * ∑ p ∈ pairsHi N, ‖α p‖ ^ 2) := by
        rw [stepC]; gcongr
    _ = 2 * H * LT * Y * ∑ p ∈ pairs N, ‖α p‖ ^ 2 := by rw [← hsumAll]; ring
    _ ≤ 2 * (1 + Real.log N) * LT * Y * ∑ p ∈ pairs N, ‖α p‖ ^ 2 := by gcongr
    _ = _ := by rw [hLT, hY]; ring

open scoped Classical in
theorem norm_sum_lamΘ_le (Θ : ThetaSel) {q k : ℕ} (χ : DirichletCharacter ℂ q)
    (θ : DirichletCharacter ℂ k) (t N : ℝ) (α : ℕ × ℕ → ℂ) :
    ‖∑ p ∈ pairs N, α p * lamΘ Θ χ θ t p‖ ^ 2 ≤ ‖∑ p ∈ pairs N, α p * lam χ θ t p‖ ^ 2 := by
  unfold lamΘ
  split_ifs
  · exact le_rfl
  · simp

theorem continuous_lamΘ (Θ : ThetaSel) {q k : ℕ} (χ : DirichletCharacter ℂ q)
    (θ : DirichletCharacter ℂ k) (p : ℕ × ℕ) : Continuous fun t ↦ lamΘ Θ χ θ t p := by
  unfold lamΘ lam
  split_ifs
  · fun_prop
  · exact continuous_const

open scoped Classical in
/-- `Δ_Θ ≤ Δ`. -/
theorem youngSum_le_all (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) :
    youngSum Θ Q k T N α ≤ youngSumAll Q k T N α := by
  unfold youngSum youngSumAll
  refine setIntegral_mono_on ?_ ?_ ?_ fun t _ ↦ ?_
  · refine (Continuous.integrableOn_Icc (a := -|T|) (b := |T|) ?_).mono_set ?_
    · refine continuous_finsetSum _ fun q _ ↦ continuous_finsetSum _ fun χ _ ↦
        continuous_finsetSum _ fun θ _ ↦ ((continuous_finsetSum _ fun p _ ↦
          continuous_const.mul (continuous_lamΘ Θ χ θ p)).norm.pow 2)
    · intro t ht
      simp only [dyadic, Set.mem_ofPred_eq] at ht
      exact abs_le.1 (ht.2.trans (le_abs_self T))
  · refine (Continuous.integrableOn_Icc (a := -|T|) (b := |T|) ?_).mono_set ?_
    · unfold lam; fun_prop
    · intro t ht
      simp only [dyadic, Set.mem_ofPred_eq] at ht
      exact abs_le.1 (ht.2.trans (le_abs_self T))
  · exact measurableSet_le measurable_const continuous_abs.measurable |>.inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  · exact sum_le_sum fun q _ ↦ sum_le_sum fun χ _ ↦ sum_le_sum fun θ _ ↦
      norm_sum_lamΘ_le Θ χ θ t N α

open scoped Classical in
/-- **Young's trivial bound (1.5)**:
`Δ_Θ(Q, k, T, N) ≤ 6200 (1 + log N)(1 + log T)(Q²kT√N + N)`. -/
theorem trivial_bound {Θ : ThetaSel} {Q T N : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hN : 1 ≤ N) :
    YoungBound Θ Q k T N
      (6200 * (1 + Real.log N) * (1 + Real.log T) * (Q ^ 2 * k * T * Real.sqrt N + N)) :=
  fun α ↦ (youngSum_le_all Θ Q k T N α).trans (trivial_bound_all hQ hk hT hN α)

end Young.Hybrid
