/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Norm

/-!
# Monotonicity of `Δ` in `N` (Young's Lemma 2.1)

If `Ps` is a set of primes `p ≥ P`, none dividing `k`, with `|Ps| log P ≥ 2 (log Q + 2 log N)`, and
`Δ(Q, k, T, Np) ≤ D` for every `p ∈ Ps`, then `Δ(Q, k, T, N) ≤ 4D` (`youngBound_of_mul_prime`).

The proof is Young's (after Forti–Viola and Heath-Brown): average over `p ∈ Ps`; the moduli `q`
divisible by `p` and the pairs with `p ∣ ab` are rare and cost at most `Δ(Q, k, T, N)/2`; for the
others, `(a, b) ↦ (pa, b)` maps the pairs of size `N` to pairs of size `Np`, and
`λ(pa, b) = ψ(p) p^{it} λ(a, b)` with `|ψ(p) p^{it}| = 1`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

/-! ### Counting prime divisors -/

/-- At most `log n / log P` primes `≥ P` divide `n ≥ 1`. -/
theorem card_primes_dvd_mul_log_le (Ps : Finset ℕ) (hprime : ∀ p ∈ Ps, p.Prime) {P : ℝ}
    (hP : 1 < P) (hpP : ∀ p ∈ Ps, P ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    ((Ps.filter (· ∣ n)).card : ℝ) * Real.log P ≤ Real.log n := by
  have hdvd : (∏ p ∈ Ps.filter (· ∣ n), p) ∣ n :=
    Finset.prod_primes_dvd n (fun p hp ↦ (hprime p (mem_filter.1 hp).1).prime)
      (fun p hp ↦ (mem_filter.1 hp).2)
  have hle : (∏ p ∈ Ps.filter (· ∣ n), p) ≤ n := Nat.le_of_dvd (by omega) hdvd
  have h1 : P ^ (Ps.filter (· ∣ n)).card ≤ ((∏ p ∈ Ps.filter (· ∣ n), p : ℕ) : ℝ) := by
    push_cast
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ by linarith) (fun p hp ↦ hpP p (mem_filter.1 hp).1)
  have h2 : P ^ (Ps.filter (· ∣ n)).card ≤ (n : ℝ) := h1.trans (by exact_mod_cast hle)
  have := Real.log_le_log (by positivity) h2
  rwa [Real.log_pow] at this

/-! ### Multiplying `a` by a prime -/

theorem norm_char_eq_one {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (h : Nat.Coprime n q) :
    ‖χ n‖ = 1 := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n q).2 h
  rw [← hu]; exact χ.unit_norm_eq_one u

theorem lam_mul_left {q k : ℕ} (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k) (t : ℝ)
    {p a b : ℕ} (hp : 1 ≤ p) (ha : 1 ≤ a) :
    lam χ θ t (p * a, b) = (χ p * θ p * eit t p) * lam χ θ t (a, b) := by
  unfold lam eit
  have hlog : Real.log ((p * a : ℕ) : ℝ) = Real.log p + Real.log a := by
    push_cast
    exact Real.log_mul (by positivity) (by positivity)
  simp only
  rw [hlog]
  have : Complex.exp ((t * (Real.log p + Real.log a - Real.log b) : ℝ) * Complex.I) =
      Complex.exp ((t * Real.log p : ℝ) * Complex.I) *
        Complex.exp ((t * (Real.log a - Real.log b) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]
  push_cast
  simp only [map_mul]
  ring

theorem lamΘ_mul_left (Θ : ThetaSel) {q k : ℕ} (χ : DirichletCharacter ℂ q)
    (θ : DirichletCharacter ℂ k) (t : ℝ) {p a b : ℕ} (hp : 1 ≤ p) (ha : 1 ≤ a) :
    lamΘ Θ χ θ t (p * a, b) = (χ p * θ p * eit t p) * lamΘ Θ χ θ t (a, b) := by
  classical
  unfold lamΘ
  split_ifs
  · exact lam_mul_left χ θ t hp ha
  · simp

/-- The coefficients `δ(A, b) = γ(A/p, b)` on the pairs of size `Np` coming from pairs `(a, b)`
of size `N` with `p ∤ ab`. -/
noncomputable def liftCoeff (N : ℝ) (p : ℕ) (γ : ℕ × ℕ → ℂ) (y : ℕ × ℕ) : ℂ := by
  classical
  exact if p ∣ y.1 ∧ (y.1 / p, y.2) ∈ pairs N ∧ ¬ p ∣ y.1 / p * y.2 then γ (y.1 / p, y.2) else 0

theorem mem_pairs_mul {N : ℝ} {p : ℕ} (hp : p.Prime) {x : ℕ × ℕ} (hx : x ∈ pairs N)
    (hpx : ¬ p ∣ x.1 * x.2) : (p * x.1, x.2) ∈ pairs (N * p) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  unfold pairs at hx ⊢
  rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hx ⊢
  obtain ⟨⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩, hcop, hlo, hhi⟩ := hx
  have hpb : ¬ p ∣ x.2 := fun h ↦ hpx (Dvd.dvd.mul_left h _)
  push_cast at hlo hhi ⊢
  have hab : (1 : ℝ) ≤ x.1 * x.2 := by
    have : (1 : ℝ) ≤ x.1 := by exact_mod_cast ha1
    have : (1 : ℝ) ≤ x.2 := by exact_mod_cast hb1
    nlinarith
  refine ⟨⟨⟨by nlinarith [hp.one_lt], Nat.le_floor ?_⟩, ⟨hb1, Nat.le_floor ?_⟩⟩, ?_, ?_, ?_⟩
  · push_cast
    have : (x.1 : ℝ) ≤ x.1 * x.2 := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hb1)
    nlinarith
  · have : (x.2 : ℝ) ≤ x.1 * x.2 := le_mul_of_one_le_left (by positivity) (by exact_mod_cast ha1)
    nlinarith
  · exact Nat.coprime_mul_iff_left.2 ⟨(Nat.Prime.coprime_iff_not_dvd hp).2 hpb, hcop⟩
  · nlinarith
  · nlinarith

theorem sum_liftCoeff' {β : Type*} [AddCommMonoid β] {N : ℝ} {p : ℕ} (hp : p.Prime)
    (γ : ℕ × ℕ → ℂ) (F : ℂ → ℕ × ℕ → β) (hF : ∀ y, F 0 y = 0) :
    ∑ y ∈ pairs (N * p), F (liftCoeff N p γ y) y =
      ∑ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), F (γ x) (p * x.1, x.2) := by
  classical
  have hp0 : 0 < p := hp.pos
  set φ : ℕ × ℕ → ℕ × ℕ := fun x ↦ (p * x.1, x.2) with hφ
  have hinj : Set.InjOn φ ((pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2) : Set (ℕ × ℕ)) := by
    intro x _ y _ h
    simp only [hφ, Prod.mk.injEq] at h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp0 h.1) h.2
  have hval : ∀ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), liftCoeff N p γ (φ x) = γ x := by
    intro x hx
    rw [mem_filter] at hx
    simp only [liftCoeff, hφ, Nat.mul_div_cancel_left _ hp0]
    rw [if_pos (show _ from ⟨dvd_mul_right p _, hx.1, hx.2⟩)]
  rw [← sum_subset (s₁ := ((pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2)).image φ)
    (s₂ := pairs (N * p)) (f := fun y ↦ F (liftCoeff N p γ y) y), sum_image hinj]
  · exact sum_congr rfl fun x hx ↦ by rw [hval x hx]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [mem_filter] at hx
    exact mem_pairs_mul hp hx.1 hx.2
  · intro y _ hy
    simp only [liftCoeff]
    split_ifs with h
    · exfalso
      apply hy
      refine mem_image.2 ⟨(y.1 / p, y.2), mem_filter.2 ⟨h.2.1, h.2.2⟩, ?_⟩
      simp only [hφ]
      exact Prod.ext (Nat.mul_div_cancel' h.1) rfl
    · exact hF y

theorem sum_liftCoeff {N : ℝ} {p : ℕ} (hp : p.Prime) (γ : ℕ × ℕ → ℂ) (f : ℕ × ℕ → ℂ) :
    ∑ y ∈ pairs (N * p), liftCoeff N p γ y * f y =
      ∑ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), γ x * f (p * x.1, x.2) :=
  sum_liftCoeff' hp γ (fun z y ↦ z * f y) (fun y ↦ zero_mul _)

theorem sum_norm_liftCoeff_le {N : ℝ} {p : ℕ} (hp : p.Prime) (γ : ℕ × ℕ → ℂ) :
    ∑ y ∈ pairs (N * p), ‖liftCoeff N p γ y‖ ^ 2 ≤ ∑ x ∈ pairs N, ‖γ x‖ ^ 2 := by
  rw [sum_liftCoeff' hp γ (fun z _ ↦ ‖z‖ ^ 2) (fun y ↦ by simp)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _

/-! ### The argument -/

open scoped Classical in
/-- The integrand of `youngSum`. -/
noncomputable def famG (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (N : ℝ) (γ : ℕ × ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ q ∈ moduli Q k, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∑ θ : DirichletCharacter ℂ k, ‖∑ x ∈ pairs N, γ x * lamΘ Θ χ θ t x‖ ^ 2

variable {Θ : ThetaSel}

theorem youngSum_eq_famG (Q : ℝ) (k : ℕ) (T N : ℝ) (γ : ℕ × ℕ → ℂ) :
    youngSum Θ Q k T N γ = ∫ t in dyadic T, famG Θ Q k N γ t := rfl

theorem continuous_famG (Q : ℝ) (k : ℕ) (N : ℝ) (γ : ℕ × ℕ → ℂ) :
    Continuous (famG Θ Q k N γ) := by
  unfold famG
  exact continuous_finsetSum _ fun q _ ↦ continuous_finsetSum _ fun χ _ ↦
    continuous_finsetSum _ fun θ _ ↦ ((continuous_finsetSum _ fun p _ ↦
      continuous_const.mul (continuous_lamΘ Θ χ θ p)).norm.pow 2)

theorem famG_nonneg (Q : ℝ) (k : ℕ) (N : ℝ) (γ : ℕ × ℕ → ℂ) (t : ℝ) : 0 ≤ famG Θ Q k N γ t := by
  unfold famG; positivity

theorem dyadic_subset (T : ℝ) : dyadic T ⊆ Set.Icc (-|T|) |T| := by
  intro t ht
  simp only [dyadic, Set.mem_ofPred_eq] at ht
  have := le_abs_self T
  exact abs_le.1 (ht.2.trans this)

theorem integrableOn_dyadic {f : ℝ → ℝ} (hf : Continuous f) (T : ℝ) :
    IntegrableOn f (dyadic T) :=
  hf.integrableOn_Icc.mono_set (dyadic_subset T)

/-- The coefficients restricted to `p ∣ ab`. -/
noncomputable def divCoeff (p : ℕ) (γ : ℕ × ℕ → ℂ) (x : ℕ × ℕ) : ℂ := by
  classical
  exact if p ∣ x.1 * x.2 then γ x else 0

theorem mem_moduli {Q : ℝ} {k q : ℕ} (hq : q ∈ moduli Q k) :
    1 ≤ q ∧ (q : ℝ) ≤ Q ∧ Q / 2 < q ∧ Nat.Coprime q k := by
  unfold moduli at hq
  rw [mem_filter, mem_Icc] at hq
  refine ⟨hq.1.1, ?_, hq.2.1, hq.2.2⟩
  have h1 : (q : ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast hq.1.2
  have h2 : (0 : ℝ) < Q := by
    have : (0 : ℝ) < q := by exact_mod_cast hq.1.1
    by_contra h; push Not at h
    have : ⌊Q⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
    have := hq.1.2; omega
  exact h1.trans (Nat.floor_le h2.le)

open scoped Classical in
/-- The pointwise inequality behind Lemma 2.1. -/
theorem pointwise_monoN {Q N P : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hP : 1 < P) (Ps : Finset ℕ)
    (hprime : ∀ p ∈ Ps, p.Prime) (hpk : ∀ p ∈ Ps, ¬ p ∣ k) (hpP : ∀ p ∈ Ps, P ≤ p)
    (γ : ℕ × ℕ → ℂ) (t : ℝ) :
    (Ps.card : ℝ) * famG Θ Q k N γ t ≤ Real.log Q / Real.log P * famG Θ Q k N γ t +
      ∑ p ∈ Ps, (2 * famG Θ Q k (N * p) (liftCoeff N p γ) t + 2 * famG Θ Q k N (divCoeff p γ) t) := by
  have hlogP : 0 < Real.log P := Real.log_pos hP
  set Y : ℕ → ℝ := fun q ↦ ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∑ θ : DirichletCharacter ℂ k, ‖∑ x ∈ pairs N, γ x * lamΘ Θ χ θ t x‖ ^ 2 with hY
  have hY0 : ∀ q, 0 ≤ Y q := fun q ↦ by simp only [hY]; positivity
  have hG : famG Θ Q k N γ t = ∑ q ∈ moduli Q k, Y q := rfl
  -- split the moduli according to `p ∣ q`
  have hsplit : (Ps.card : ℝ) * famG Θ Q k N γ t =
      ∑ p ∈ Ps, ∑ q ∈ (moduli Q k).filter (fun q ↦ p ∣ q), Y q +
        ∑ p ∈ Ps, ∑ q ∈ (moduli Q k).filter (fun q ↦ ¬ p ∣ q), Y q := by
    rw [← sum_add_distrib, hG, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun p _ ↦ (sum_filter_add_sum_filter_not _ _ _).symm
  -- the moduli divisible by some `p ∈ Ps`
  have partA : ∑ p ∈ Ps, ∑ q ∈ (moduli Q k).filter (fun q ↦ p ∣ q), Y q ≤
      Real.log Q / Real.log P * famG Θ Q k N γ t := by
    rw [hG, mul_sum]
    calc ∑ p ∈ Ps, ∑ q ∈ (moduli Q k).filter (fun q ↦ p ∣ q), Y q
        = ∑ q ∈ moduli Q k, ((Ps.filter (· ∣ q)).card : ℝ) * Y q := by
          simp_rw [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun q _ ↦ ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ moduli Q k, Real.log Q / Real.log P * Y q := by
          refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (hY0 q)
          obtain ⟨hq1, hqQ, -, -⟩ := mem_moduli hq
          rw [le_div_iff₀ hlogP]
          exact (card_primes_dvd_mul_log_le Ps hprime hP hpP hq1).trans
            (Real.log_le_log (by exact_mod_cast hq1) hqQ)
  -- the other moduli
  have partB : ∀ p ∈ Ps, ∑ q ∈ (moduli Q k).filter (fun q ↦ ¬ p ∣ q), Y q ≤
      2 * famG Θ Q k (N * p) (liftCoeff N p γ) t + 2 * famG Θ Q k N (divCoeff p γ) t := by
    intro p hp
    have hpp := hprime p hp
    unfold famG
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine (sum_le_sum fun q hq ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ ↦ by positivity)
    rw [mem_filter] at hq
    have hpq : Nat.Coprime p q := (Nat.Prime.coprime_iff_not_dvd hpp).2 hq.2
    have hpk' : Nat.Coprime p k := (Nat.Prime.coprime_iff_not_dvd hpp).2 (hpk p hp)
    simp only [hY]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun χ _ ↦ ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun θ _ ↦ ?_
    have hc : ‖χ p * θ p * eit t p‖ = 1 := by
      rw [norm_mul, norm_mul, norm_char_eq_one χ hpq, norm_char_eq_one θ hpk', norm_eit]; ring
    have e1 : ∑ x ∈ pairs N, γ x * lamΘ Θ χ θ t x =
        ∑ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), γ x * lamΘ Θ χ θ t x +
          ∑ x ∈ pairs N, divCoeff p γ x * lamΘ Θ χ θ t x := by
      rw [← sum_filter_add_sum_filter_not (pairs N) (fun x ↦ ¬ p ∣ x.1 * x.2)]
      congr 1
      simp only [not_not, divCoeff]
      rw [sum_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    have e2 : ∑ y ∈ pairs (N * p), liftCoeff N p γ y * lamΘ Θ χ θ t y =
        (χ p * θ p * eit t p) *
          ∑ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), γ x * lamΘ Θ χ θ t x := by
      rw [sum_liftCoeff hpp, mul_sum]
      refine sum_congr rfl fun x hx ↦ ?_
      rw [lamΘ_mul_left Θ χ θ t hpp.one_lt.le (mem_pairs (mem_filter.1 hx).1).1]
      ring
    have e3 : ‖∑ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), γ x * lamΘ Θ χ θ t x‖ =
        ‖∑ y ∈ pairs (N * p), liftCoeff N p γ y * lamΘ Θ χ θ t y‖ := by
      rw [e2, norm_mul, hc, one_mul]
    rw [e1]
    refine (norm_add_sq_le' _ _).trans (le_of_eq ?_)
    rw [e3]
  rw [hsplit]
  have := sum_le_sum partB
  linarith

theorem sum_norm_divCoeff_le {N P : ℝ} (hP : 1 < P) (Ps : Finset ℕ) (hprime : ∀ p ∈ Ps, p.Prime)
    (hpP : ∀ p ∈ Ps, P ≤ p) (γ : ℕ × ℕ → ℂ) :
    ∑ p ∈ Ps, ∑ x ∈ pairs N, ‖divCoeff p γ x‖ ^ 2 ≤
      Real.log N / Real.log P * ∑ x ∈ pairs N, ‖γ x‖ ^ 2 := by
  classical
  have hlogP : 0 < Real.log P := Real.log_pos hP
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  have e : ∑ p ∈ Ps, ‖divCoeff p γ x‖ ^ 2 = ((Ps.filter (· ∣ x.1 * x.2)).card : ℝ) * ‖γ x‖ ^ 2 := by
    simp only [divCoeff]
    rw [card_eq_sum_ones, Nat.cast_sum, sum_mul, sum_filter]
    refine sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  obtain ⟨ha, hb, hab⟩ := mem_pairs hx
  have h1 : 1 ≤ x.1 * x.2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [le_div_iff₀ hlogP]
  refine (card_primes_dvd_mul_log_le Ps hprime hP hpP h1).trans ?_
  push_cast
  exact Real.log_le_log (by have : (1:ℝ) ≤ x.1 * x.2 := by exact_mod_cast h1
                            linarith) hab

/-- **Young's Lemma 2.1** (monotonicity in `N`), in the form used by the bootstrap. -/
theorem youngBound_of_mul_prime {Q T N P D : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hN : 1 ≤ N) (hP : 1 < P) (Ps : Finset ℕ) (hne : Ps.Nonempty) (hprime : ∀ p ∈ Ps, p.Prime)
    (hpk : ∀ p ∈ Ps, ¬ p ∣ k) (hpP : ∀ p ∈ Ps, P ≤ p)
    (hcard : 2 * (Real.log Q + 2 * Real.log N) ≤ Ps.card * Real.log P) (hD : 0 ≤ D)
    (hb : ∀ p ∈ Ps, YoungBound Θ Q k T (N * p) D) : YoungBound Θ Q k T N (4 * D) := by
  have h0 := exists_youngBound (Θ := Θ) hQ hk hT hN
  set Δ₀ := youngNorm Θ Q k T N with hΔ₀
  have hΔ0 : 0 ≤ Δ₀ := youngNorm_nonneg h0
  have hΔ := youngBound_youngNorm h0
  have key : YoungBound Θ Q k T N (Δ₀ / 2 + 2 * D) := by
    intro γ
    set A := ∑ x ∈ pairs N, ‖γ x‖ ^ 2 with hA
    have hA0 : 0 ≤ A := sum_nonneg fun _ _ ↦ sq_nonneg _
    set S := youngSum Θ Q k T N γ with hS
    have hlogP : 0 < Real.log P := Real.log_pos hP
    have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
    have hc : (1 : ℝ) ≤ Ps.card := by exact_mod_cast hne.card_pos
    -- integrate the pointwise inequality
    have hint : (Ps.card : ℝ) * S ≤ Real.log Q / Real.log P * S +
        ∑ p ∈ Ps, (2 * youngSum Θ Q k T (N * p) (liftCoeff N p γ) +
          2 * youngSum Θ Q k T N (divCoeff p γ)) := by
      classical
      simp only [hS, youngSum_eq_famG]
      rw [← integral_const_mul, ← integral_const_mul]
      have hI : ∀ (M : ℝ) (β : ℕ × ℕ → ℂ), Integrable (famG Θ Q k M β) (volume.restrict (dyadic T)) :=
        fun M β ↦ integrableOn_dyadic (continuous_famG Q k M β) T
      have hsum : ∑ p ∈ Ps, ((2 * ∫ t in dyadic T, famG Θ Q k (N * p) (liftCoeff N p γ) t) +
          2 * ∫ t in dyadic T, famG Θ Q k N (divCoeff p γ) t) =
          ∫ t in dyadic T, ∑ p ∈ Ps, (2 * famG Θ Q k (N * p) (liftCoeff N p γ) t +
            2 * famG Θ Q k N (divCoeff p γ) t) := by
        rw [integral_finsetSum Ps fun p _ ↦ (show Integrable (fun t ↦
          2 * famG Θ Q k (N * p) (liftCoeff N p γ) t + 2 * famG Θ Q k N (divCoeff p γ) t)
            (volume.restrict (dyadic T)) from ((hI _ _).const_mul 2).add ((hI _ _).const_mul 2))]
        refine sum_congr rfl fun p _ ↦ ?_
        rw [integral_add ((hI _ _).const_mul 2) ((hI _ _).const_mul 2), integral_const_mul,
          integral_const_mul]
      have hJ : Integrable (fun t ↦ ∑ p ∈ Ps, (2 * famG Θ Q k (N * p) (liftCoeff N p γ) t +
          2 * famG Θ Q k N (divCoeff p γ) t)) (volume.restrict (dyadic T)) :=
        integrable_finsetSum _ fun p _ ↦ ((hI _ _).const_mul 2).add ((hI _ _).const_mul 2)
      have hK : Integrable (fun t ↦ Real.log Q / Real.log P * famG Θ Q k N γ t)
          (volume.restrict (dyadic T)) := (hI _ _).const_mul _
      rw [hsum, ← integral_add hK hJ]
      refine integral_mono ((hI _ _).const_mul _) (hK.add hJ) fun t ↦ ?_
      exact pointwise_monoN hQ hP Ps hprime hpk hpP γ t
    have hlift : ∀ p ∈ Ps, youngSum Θ Q k T (N * p) (liftCoeff N p γ) ≤ D * A := fun p hp ↦
      (hb p hp _).trans (mul_le_mul_of_nonneg_left (sum_norm_liftCoeff_le (hprime p hp) γ) hD)
    have hdiv : ∑ p ∈ Ps, youngSum Θ Q k T N (divCoeff p γ) ≤
        Δ₀ * (Real.log N / Real.log P * A) := by
      calc ∑ p ∈ Ps, youngSum Θ Q k T N (divCoeff p γ)
          ≤ ∑ p ∈ Ps, Δ₀ * ∑ x ∈ pairs N, ‖divCoeff p γ x‖ ^ 2 := sum_le_sum fun p _ ↦ hΔ _
        _ = Δ₀ * ∑ p ∈ Ps, ∑ x ∈ pairs N, ‖divCoeff p γ x‖ ^ 2 := (mul_sum _ _ _).symm
        _ ≤ Δ₀ * (Real.log N / Real.log P * A) :=
          mul_le_mul_of_nonneg_left (sum_norm_divCoeff_le hP Ps hprime hpP γ) hΔ0
    have hSle : S ≤ Δ₀ * A := hΔ γ
    have hS0 : 0 ≤ S := setIntegral_nonneg_of_ae_restrict
      (Filter.Eventually.of_forall fun t ↦ famG_nonneg Q k N γ t)
    have hR : ∑ p ∈ Ps, (2 * youngSum Θ Q k T (N * p) (liftCoeff N p γ) +
        2 * youngSum Θ Q k T N (divCoeff p γ)) ≤
        2 * (Ps.card * (D * A)) + 2 * (Δ₀ * (Real.log N / Real.log P * A)) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have := sum_le_sum hlift
      rw [sum_const, nsmul_eq_mul] at this
      linarith
    have hQS : Real.log Q / Real.log P * S ≤ Real.log Q / Real.log P * (Δ₀ * A) :=
      mul_le_mul_of_nonneg_left hSle (div_nonneg hlogQ hlogP.le)
    -- multiply through by `log P`
    have h3 : (Ps.card * Real.log P) * S ≤
        (Real.log Q + 2 * Real.log N) * (Δ₀ * A) + (Ps.card * Real.log P) * (2 * D * A) := by
      have := hint.trans (add_le_add hQS hR)
      have e1 : Real.log Q / Real.log P * (Δ₀ * A) * Real.log P = Real.log Q * (Δ₀ * A) := by
        field_simp
      have e2 : Δ₀ * (Real.log N / Real.log P * A) * Real.log P = Real.log N * (Δ₀ * A) := by
        field_simp
      have := mul_le_mul_of_nonneg_right this hlogP.le
      nlinarith
    have hcL : 0 < Ps.card * Real.log P := by positivity
    have h4 : (Real.log Q + 2 * Real.log N) * (Δ₀ * A) ≤
        (Ps.card * Real.log P) * (Δ₀ / 2 * A) := by
      have : 0 ≤ Δ₀ * A := mul_nonneg hΔ0 hA0
      nlinarith
    have h5 : (Ps.card * Real.log P) * S ≤ (Ps.card * Real.log P) * ((Δ₀ / 2 + 2 * D) * A) := by
      nlinarith
    exact le_of_mul_le_mul_left h5 hcL
  have := youngNorm_le_of_self h0 (by positivity : 0 ≤ 2 * D) key
  rwa [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at this

end Young.Hybrid
