/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Characters
import Young.Hybrid.Duality

/-!
# Monotonicity of `Δ` in `Q` (Young's Lemma 2.2)

If `Ps` is a set of primes `p ≥ P > 2`, none dividing `k`, with
`|Ps| log P ≥ 2 (log N + 2 log Q)`, and `Δ(Qp, k, T, N) ≤ D` for every `p ∈ Ps`, then
`Δ(Q, k, T, N) ≤ 4D` (`youngBound_of_mul_prime_Q`).

The proof is Young's, in the dual form: average over `p ∈ Ps`; the pairs with `p ∣ ab` and the
moduli with `p ∣ q` are rare and cost at most `Δ(Q, k, T, N)/2`; for the rest, fix one primitive
`ψ` mod `p`.  Multiplying by `ψ(a) \bar ψ(b)` (of modulus `1` when `p ∤ ab`) turns `λ_{χθ}` into
`λ_{(χψ)θ}`, and `(q, χ) ↦ (qp, χψ)` maps the family at level `Q` injectively into the family at
level `Qp` (`isPrimitive_prodChar`, `prodChar_injective_left`).  Unlike Young, we need only one
`ψ` for each `p`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

variable {k : ℕ} {Θ : ThetaSel}

/-! ### Generalities on the family -/

theorem fam_filter_add {M : Type*} [AddCommMonoid M] (Qs : Finset ℕ) (P : ℕ → Prop)
    [DecidablePred P] (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → M) :
    fam (Qs.filter P) k f + fam (Qs.filter (fun q ↦ ¬ P q)) k f = fam Qs k f := by
  unfold fam
  exact sum_filter_add_sum_filter_not _ _ _

theorem fam_mono_set {Qs Qs' : Finset ℕ} (h : Qs' ⊆ Qs)
    {f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ}
    (hf : ∀ q χ θ, 0 ≤ f q χ θ) : fam Qs' k f ≤ fam Qs k f := by
  unfold fam
  exact sum_le_sum_of_subset_of_nonneg h fun q _ _ ↦
    sum_nonneg fun χ _ ↦ sum_nonneg fun θ _ ↦ hf q χ θ

theorem genBound_mono_set {Qs Qs' : Finset ℕ} (h : Qs' ⊆ Qs) {T N D : ℝ} {Λ : Kern k}
    (hb : GenBound Qs k T N Λ D) : GenBound Qs' k T N Λ D := fun α ↦
  (fam_mono_set h fun _ _ _ ↦ setIntegral_nonneg_of_ae_restrict
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).trans (hb α)

theorem betaNormSq_mono_set {Qs Qs' : Finset ℕ} (h : Qs' ⊆ Qs) (T : ℝ) (β : Coef k) :
    betaNormSq Qs' k T β ≤ betaNormSq Qs k T β :=
  fam_mono_set h fun _ _ _ ↦ setIntegral_nonneg_of_ae_restrict
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- On average over `p ∈ Ps`, the part of a sum over moduli with `p ∣ q` is small. -/
theorem sum_sum_filter_dvd_le {Q P : ℝ} (hP : 1 < P) (Ps : Finset ℕ) (hprime : ∀ p ∈ Ps, p.Prime)
    (hpP : ∀ p ∈ Ps, P ≤ p) (Y : ℕ → ℝ) (hY : ∀ q, 0 ≤ Y q) :
    ∑ p ∈ Ps, ∑ q ∈ (moduli Q k).filter (fun q ↦ p ∣ q), Y q ≤
      Real.log Q / Real.log P * ∑ q ∈ moduli Q k, Y q := by
  classical
  have hlogP : 0 < Real.log P := Real.log_pos hP
  rw [mul_sum]
  calc ∑ p ∈ Ps, ∑ q ∈ (moduli Q k).filter (fun q ↦ p ∣ q), Y q
      = ∑ q ∈ moduli Q k, ((Ps.filter (· ∣ q)).card : ℝ) * Y q := by
        simp_rw [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ moduli Q k, Real.log Q / Real.log P * Y q := by
        refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (hY q)
        obtain ⟨hq1, hqQ, -, -⟩ := mem_moduli hq
        rw [le_div_iff₀ hlogP]
        exact (card_primes_dvd_mul_log_le Ps hprime hP hpP hq1).trans
          (Real.log_le_log (by exact_mod_cast hq1) hqQ)

/-- On average over `p ∈ Ps`, the part of a sum over pairs with `p ∣ ab` is small. -/
theorem sum_sum_pairs_dvd_le {N P : ℝ} (hP : 1 < P) (Ps : Finset ℕ) (hprime : ∀ p ∈ Ps, p.Prime)
    (hpP : ∀ p ∈ Ps, P ≤ p) (W : ℕ × ℕ → ℝ) (hW : ∀ x, 0 ≤ W x) :
    ∑ p ∈ Ps, ∑ x ∈ (pairs N).filter (fun x ↦ p ∣ x.1 * x.2), W x ≤
      Real.log N / Real.log P * ∑ x ∈ pairs N, W x := by
  classical
  have hlogP : 0 < Real.log P := Real.log_pos hP
  rw [mul_sum]
  calc ∑ p ∈ Ps, ∑ x ∈ (pairs N).filter (fun x ↦ p ∣ x.1 * x.2), W x
      = ∑ x ∈ pairs N, ((Ps.filter (· ∣ x.1 * x.2)).card : ℝ) * W x := by
        simp_rw [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ pairs N, Real.log N / Real.log P * W x := by
        refine sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right ?_ (hW x)
        obtain ⟨ha, hb, hab⟩ := mem_pairs hx
        have h1 : 1 ≤ x.1 * x.2 := Nat.one_le_iff_ne_zero.2 (by positivity)
        have h1' : (1 : ℝ) ≤ x.1 * x.2 := by exact_mod_cast h1
        rw [le_div_iff₀ hlogP]
        refine (card_primes_dvd_mul_log_le Ps hprime hP hpP h1).trans ?_
        push_cast
        exact Real.log_le_log (by linarith) hab

/-! ### Twisting by `ψ` mod `p` -/

/-- The twisted kernel `λ_{(χψ)θ,t}`. -/
noncomputable def lamPsi (Θ : ThetaSel) {p : ℕ} (ψ : DirichletCharacter ℂ p) : Kern k :=
  fun _ χ θ t x ↦ lamΘ Θ (prodChar χ ψ) θ t x

theorem continuous_lamPsi (Θ : ThetaSel) {p : ℕ} (ψ : DirichletCharacter ℂ p) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k) (x : ℕ × ℕ) :
    Continuous fun t ↦ lamPsi (k := k) Θ ψ q χ θ t x :=
  continuous_lamΘ Θ _ θ x

theorem lam_prodChar {q p : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ p)
    (θ : DirichletCharacter ℂ k) (t : ℝ) (x : ℕ × ℕ) :
    lam (prodChar χ ψ) θ t x = (ψ x.1 * (starRingEnd ℂ) (ψ x.2)) * lam χ θ t x := by
  unfold lam
  rw [prodChar_apply, prodChar_apply]
  simp only [map_mul]
  ring

theorem lamΘ_prodChar (Θ : ThetaSel) {q p : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ p) (θ : DirichletCharacter ℂ k) (t : ℝ) (x : ℕ × ℕ) :
    lamΘ Θ (prodChar χ ψ) θ t x = (ψ x.1 * (starRingEnd ℂ) (ψ x.2)) * lamΘ Θ χ θ t x := by
  classical
  unfold lamΘ
  split_ifs
  · exact lam_prodChar χ ψ θ t x
  · simp

theorem dualVec_lamPsi (Θ : ThetaSel) {p : ℕ} (ψ : DirichletCharacter ℂ p) (Qs : Finset ℕ) (T : ℝ)
    (β : Coef k) (x : ℕ × ℕ) :
    dualVec Qs k T (lamPsi Θ ψ) β x =
      (ψ x.1 * (starRingEnd ℂ) (ψ x.2)) * dualVec Qs k T (lamK Θ k) β x := by
  unfold dualVec
  rw [mul_fam]
  unfold fam
  refine sum_congr rfl fun q _ ↦ sum_congr rfl fun χ _ ↦ sum_congr rfl fun θ _ ↦ ?_
  beta_reduce
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [lamPsi, lamK, lamΘ_prodChar]
  ring

theorem mem_moduli_mul {Q : ℝ} {p q : ℕ} (hp : p.Prime) (hpk : ¬ p ∣ k) (hq : q ∈ moduli Q k) :
    q * p ∈ moduli (Q * p) k := by
  obtain ⟨hq1, hqQ, hQq, hqk⟩ := mem_moduli hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold moduli
  rw [mem_filter, mem_Icc]
  refine ⟨⟨Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) hp.ne_zero), Nat.le_floor ?_⟩, ?_, ?_⟩
  · push_cast; exact mul_le_mul_of_nonneg_right hqQ hp0.le
  · push_cast
    have := mul_lt_mul_of_pos_right hQq hp0
    linarith
  · exact Nat.coprime_mul_iff_left.2 ⟨hqk, (Nat.Prime.coprime_iff_not_dvd hp).2 hpk⟩

/-- The twisted family at level `Q` sits inside the family at level `Qp`. -/
theorem genBound_lamPsi {Q T N D : ℝ} {p : ℕ} (hp : p.Prime) (hpk : ¬ p ∣ k)
    {ψ : DirichletCharacter ℂ p} (hψ : ψ.IsPrimitive) (h : YoungBound Θ (Q * p) k T N D) :
    GenBound ((moduli Q k).filter (fun q ↦ ¬ p ∣ q)) k T N (lamPsi Θ ψ) D := by
  classical
  intro α
  refine le_trans ?_ (youngBound_iff.1 h α)
  have : NeZero p := ⟨hp.ne_zero⟩
  set g : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ :=
    fun q χ θ ↦ ∫ t in dyadic T, ‖primalSum N α (lamK Θ k) q χ θ t‖ ^ 2 with hg
  have hg0 : ∀ q χ θ, 0 ≤ g q χ θ := fun _ _ _ ↦ setIntegral_nonneg_of_ae_restrict
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  set G : ℕ → ℝ := fun q ↦ ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∑ θ : DirichletCharacter ℂ k, g q χ θ with hG
  have hG0 : ∀ q, 0 ≤ G q := fun q ↦ sum_nonneg fun χ _ ↦ sum_nonneg fun θ _ ↦ hg0 q χ θ
  have e : genSum (moduli (Q * p) k) k T N (lamK Θ k) α = ∑ q ∈ moduli (Q * p) k, G q := rfl
  rw [e]
  unfold genSum fam
  set S := (moduli Q k).filter (fun q ↦ ¬ p ∣ q)
  have step1 : ∀ q ∈ S, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ∑ θ : DirichletCharacter ℂ k,
        ∫ t in dyadic T, ‖primalSum N α (lamPsi Θ ψ) q χ θ t‖ ^ 2 ≤ G (q * p) := by
    intro q hq
    rw [mem_filter] at hq
    have hq1 := (mem_moduli hq.1).1
    have : NeZero q := ⟨by omega⟩
    have hqp : Nat.Coprime q p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hq.2).symm
    have hinj : Set.InjOn (fun χ : DirichletCharacter ℂ q ↦ prodChar χ ψ)
        ((univ.filter (·.IsPrimitive) : Finset (DirichletCharacter ℂ q)) : Set _) :=
      fun χ _ χ' _ h ↦ prodChar_injective_left hqp ψ h
    calc ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∑ θ : DirichletCharacter ℂ k,
          ∫ t in dyadic T, ‖primalSum N α (lamPsi Θ ψ) q χ θ t‖ ^ 2
        = ∑ χ' ∈ (univ.filter (·.IsPrimitive) : Finset (DirichletCharacter ℂ q)).image
            (fun χ ↦ prodChar χ ψ), ∑ θ : DirichletCharacter ℂ k, g (q * p) χ' θ := by
          rw [sum_image hinj]; rfl
      _ ≤ G (q * p) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun χ' _ _ ↦
            sum_nonneg fun θ _ ↦ hg0 _ χ' θ
          intro χ' hχ'
          obtain ⟨χ, hχ, rfl⟩ := mem_image.1 hχ'
          exact mem_filter.2 ⟨mem_univ _, isPrimitive_prodChar hqp (mem_filter.1 hχ).2 hψ⟩
  refine (sum_le_sum step1).trans ?_
  have hinj : Set.InjOn (fun q ↦ q * p) (S : Set ℕ) :=
    fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_right hp.pos h
  rw [← sum_image (f := G) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ ↦ hG0 q
  intro q' hq'
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hq'
  exact mem_moduli_mul hp hpk (mem_filter.1 hq).1

/-! ### The argument -/

/-- The dual inequality behind Lemma 2.2, for one prime `p`. -/
theorem sum_not_dvd_le {Q T N D Δ₀ : ℝ} {p : ℕ} (hp : p.Prime) (hpk : ¬ p ∣ k)
    {ψ : DirichletCharacter ℂ p} (hψ : ψ.IsPrimitive) (hD : 0 ≤ D) (hΔ0 : 0 ≤ Δ₀)
    (hb : YoungBound Θ (Q * p) k T N D) (hΔ : YoungBound Θ Q k T N Δ₀) (β : Coef k)
    (hβ : ∀ q χ θ, Continuous (β q χ θ)) :
    ∑ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), ‖dualVec (moduli Q k) k T (lamK Θ k) β x‖ ^ 2 ≤
      2 * D * betaNormSq (moduli Q k) k T β +
        2 * Δ₀ * betaNormSq ((moduli Q k).filter (fun q ↦ p ∣ q)) k T β := by
  set Snot := (moduli Q k).filter (fun q ↦ ¬ p ∣ q)
  set Sdvd := (moduli Q k).filter (fun q ↦ p ∣ q)
  have hsplit : ∀ x, dualVec (moduli Q k) k T (lamK Θ k) β x =
      dualVec Sdvd k T (lamK Θ k) β x + dualVec Snot k T (lamK Θ k) β x := fun x ↦
    (fam_filter_add (moduli Q k) (fun q ↦ p ∣ q) _).symm
  have d1 : DualBound Snot k T N (lamPsi Θ ψ) D :=
    dualBound_of_genBound (continuous_lamPsi Θ ψ) hD (genBound_lamPsi hp hpk hψ hb)
  have d2 : DualBound Sdvd k T N (lamK Θ k) Δ₀ :=
    dualBound_of_genBound (continuous_lamK Θ k) hΔ0
      (genBound_mono_set (filter_subset _ _) (youngBound_iff.1 hΔ))
  have hpt : ∀ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2),
      ‖dualVec (moduli Q k) k T (lamK Θ k) β x‖ ^ 2 ≤
        2 * ‖dualVec Snot k T (lamPsi Θ ψ) β x‖ ^ 2 + 2 * ‖dualVec Sdvd k T (lamK Θ k) β x‖ ^ 2 := by
    intro x hx
    rw [mem_filter] at hx
    have ha : ¬ p ∣ x.1 := fun h ↦ hx.2 (Dvd.dvd.mul_right h _)
    have hb' : ¬ p ∣ x.2 := fun h ↦ hx.2 (Dvd.dvd.mul_left h _)
    have hn : ‖dualVec Snot k T (lamPsi Θ ψ) β x‖ = ‖dualVec Snot k T (lamK Θ k) β x‖ := by
      rw [dualVec_lamPsi, norm_mul, norm_mul, Complex.norm_conj,
        norm_char_eq_one ψ ((Nat.Prime.coprime_iff_not_dvd hp).2 ha).symm,
        norm_char_eq_one ψ ((Nat.Prime.coprime_iff_not_dvd hp).2 hb').symm]
      ring
    rw [hsplit, hn, add_comm]
    exact norm_add_sq_le' _ _
  refine (sum_le_sum hpt).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h1 := d1 β hβ
  have h2 := d2 β hβ
  have h3 := betaNormSq_mono_set (filter_subset (fun q ↦ ¬ p ∣ q) (moduli Q k)) T β
  have := mul_le_mul_of_nonneg_left h3 hD
  nlinarith

/-- **Young's Lemma 2.2** (monotonicity in `Q`), in the form used by the bootstrap. -/
theorem youngBound_of_mul_prime_Q {Q T N P D : ℝ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hN : 1 ≤ N) (hP : 2 < P) (Ps : Finset ℕ) (hne : Ps.Nonempty) (hprime : ∀ p ∈ Ps, p.Prime)
    (hpk : ∀ p ∈ Ps, ¬ p ∣ k) (hpP : ∀ p ∈ Ps, P ≤ p)
    (hcard : 2 * (Real.log N + 2 * Real.log Q) ≤ Ps.card * Real.log P) (hD : 0 ≤ D)
    (hb : ∀ p ∈ Ps, YoungBound Θ (Q * p) k T N D) : YoungBound Θ Q k T N (4 * D) := by
  have h0 := exists_youngBound (Θ := Θ) hQ hk hT hN
  set Δ₀ := youngNorm Θ Q k T N with hΔ₀
  have hΔ0 : 0 ≤ Δ₀ := youngNorm_nonneg h0
  have hΔ := youngBound_youngNorm h0
  have hP1 : 1 < P := by linarith
  have hlogP : 0 < Real.log P := Real.log_pos hP1
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hc : (1 : ℝ) ≤ Ps.card := by exact_mod_cast hne.card_pos
  have hψ : ∀ p ∈ Ps, ∃ ψ : DirichletCharacter ℂ p, ψ.IsPrimitive := by
    intro p hp
    classical
    have h3 : (3 : ℝ) ≤ p := by
      have : (2 : ℝ) < p := by linarith [hpP p hp]
      have : 2 < p := by exact_mod_cast this
      exact_mod_cast this
    have := card_primitive_prime_ge (hprime p hp)
    have hpos : (0 : ℝ) < ((univ : Finset (DirichletCharacter ℂ p)).filter
        (·.IsPrimitive)).card := by linarith
    obtain ⟨ψ, hψ⟩ := card_pos.1 (by exact_mod_cast hpos)
    exact ⟨ψ, (mem_filter.1 hψ).2⟩
  have hdual0 : DualBound (moduli Q k) k T N (lamK Θ k) Δ₀ :=
    dualBound_of_genBound (continuous_lamK Θ k) hΔ0 (youngBound_iff.1 hΔ)
  have key : YoungBound Θ Q k T N (Δ₀ / 2 + 2 * D) := by
    refine youngBound_iff.2 (genBound_of_dualBound (continuous_lamK Θ k) (by positivity) ?_)
    intro β hβ
    set B := dualVec (moduli Q k) k T (lamK Θ k) β
    set A := betaNormSq (moduli Q k) k T β
    have hA0 : 0 ≤ A := betaNormSq_nonneg _ _ _
    set T0 := ∑ x ∈ pairs N, ‖B x‖ ^ 2
    have hT0 : T0 ≤ Δ₀ * A := hdual0 β hβ
    have hper : ∀ p ∈ Ps, ∑ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), ‖B x‖ ^ 2 ≤
        2 * D * A + 2 * Δ₀ * betaNormSq ((moduli Q k).filter (fun q ↦ p ∣ q)) k T β := by
      intro p hp
      obtain ⟨ψ, hψp⟩ := hψ p hp
      exact sum_not_dvd_le (hprime p hp) (hpk p hp) hψp hD hΔ0 (hb p hp) hΔ β hβ
    have hsplit : (Ps.card : ℝ) * T0 = ∑ p ∈ Ps,
        (∑ x ∈ (pairs N).filter (fun x ↦ p ∣ x.1 * x.2), ‖B x‖ ^ 2 +
          ∑ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), ‖B x‖ ^ 2) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun p _ ↦ (sum_filter_add_sum_filter_not _ _ _).symm
    have hA1 := sum_sum_pairs_dvd_le hP1 Ps hprime hpP (fun x ↦ ‖B x‖ ^ 2)
      (fun _ ↦ sq_nonneg _) (N := N)
    have hA2 : ∑ p ∈ Ps, betaNormSq ((moduli Q k).filter (fun q ↦ p ∣ q)) k T β ≤
        Real.log Q / Real.log P * A :=
      sum_sum_filter_dvd_le hP1 Ps hprime hpP _ fun q ↦
        sum_nonneg fun χ _ ↦ sum_nonneg fun θ _ ↦ setIntegral_nonneg_of_ae_restrict
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hB := sum_le_sum hper
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hB
    rw [sum_add_distrib] at hsplit
    have hmain : (Ps.card : ℝ) * T0 ≤ Real.log N / Real.log P * T0 +
        (Ps.card * (2 * D * A) + 2 * Δ₀ * (Real.log Q / Real.log P * A)) := by
      have := mul_le_mul_of_nonneg_left hA2 (by positivity : 0 ≤ 2 * Δ₀)
      linarith
    have h3 : (Ps.card * Real.log P) * T0 ≤
        Real.log N * T0 + (Ps.card * Real.log P) * (2 * D * A) +
          2 * Real.log Q * (Δ₀ * A) := by
      have e1 : Real.log N / Real.log P * T0 * Real.log P = Real.log N * T0 := by field_simp
      have e2 : Δ₀ * (Real.log Q / Real.log P * A) * Real.log P = Real.log Q * (Δ₀ * A) := by
        field_simp
      have := mul_le_mul_of_nonneg_right hmain hlogP.le
      nlinarith
    have hcL : 0 < Ps.card * Real.log P := by positivity
    have h4 : Real.log N * T0 ≤ Real.log N * (Δ₀ * A) := mul_le_mul_of_nonneg_left hT0 hlogN
    have h5 : (Real.log N + 2 * Real.log Q) * (Δ₀ * A) ≤
        (Ps.card * Real.log P) * (Δ₀ / 2 * A) := by
      have : 0 ≤ Δ₀ * A := mul_nonneg hΔ0 hA0
      nlinarith
    have h6 : (Ps.card * Real.log P) * T0 ≤ (Ps.card * Real.log P) * ((Δ₀ / 2 + 2 * D) * A) := by
      nlinarith
    exact le_of_mul_le_mul_left h6 hcL
  have := youngNorm_le_of_self h0 (by positivity : 0 ≤ 2 * D) key
  rwa [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at this

end Young.Hybrid
