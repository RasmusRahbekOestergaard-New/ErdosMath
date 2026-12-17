/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Divisor

/-!
# Separating `∏_{p | q₁q₂k} (1 - p^{-z})` (Theorem 1.5, stage D: the "e-trick")

On the elementary side the pair `(q₁, q₂)` carries the factor `ρ(q₁q₂k, z) = ∏_{p | q₁q₂k}(1 - p^{-z})`,
which couples `q₁` and `q₂`. With `P(q₂) = {p | q₂, p ∤ k}`,

`ρ(q₁q₂k, z) = ρ(q₁k, z) Σ_{E} 1[E ⊆ primes of q₁] g_E(q₂, z)`, where
`g_E(q₂, z) = 1[E ⊆ P(q₂)] ∏_{p ∈ E} p^{-z} ∏_{p ∈ P(q₂) \ E} (1 - p^{-z})` (`rhoF_split`).

So each `E` gives a product of a function of `q₁` and a function of `q₂`, and the bilinear form
splits into `Σ_E ⟨U_E, V_E⟩`. With a large-sieve bound `D` for every weighting of the family,
`|Σ_{(a,b)} f(a,b) Σ_{x₁,x₂} \bar c_{x₁} c_{x₂} ρ(q₁q₂k, z)| ≤ D Σ_x τ(q) τ(qk)² ‖β_x‖²`
for `|f| ≤ 1`, `Re z ≥ 0` (`etrick_bound`).
-/

open Finset Complex

namespace Young.Hybrid

/-- `ρ(m, z) = ∏_{p | m} (1 - p^{-z})`. -/
noncomputable def rhoF (m : ℕ) (z : ℂ) : ℂ := ∏ p ∈ m.primeFactors, (1 - (p : ℂ) ^ (-z))

/-- `g_E(q, z)`. -/
noncomputable def gE (k q : ℕ) (E : Finset ℕ) (z : ℂ) : ℂ :=
  if E ⊆ q.primeFactors \ k.primeFactors then
    (∏ p ∈ E, (p : ℂ) ^ (-z)) * ∏ p ∈ (q.primeFactors \ k.primeFactors) \ E, (1 - (p : ℂ) ^ (-z))
  else 0

/-- `Σ_{E ⊆ A} ∏_E x ∏_{P \ E} (1 - x) = ∏_{P \ A} (1 - x)` for `A ⊆ P`. -/
theorem sum_powerset_prod {R : Type*} [CommRing R] (x : ℕ → R) {A P : Finset ℕ} (hAP : A ⊆ P) :
    ∑ E ∈ A.powerset, (∏ p ∈ E, x p) * ∏ p ∈ P \ E, (1 - x p) = ∏ p ∈ P \ A, (1 - x p) := by
  have h := prod_add x (fun p ↦ 1 - x p) A
  simp only [add_sub_cancel, prod_const_one] at h
  have : ∑ E ∈ A.powerset, (∏ p ∈ E, x p) * ∏ p ∈ P \ E, (1 - x p) =
      (∑ E ∈ A.powerset, (∏ p ∈ E, x p) * ∏ p ∈ A \ E, (1 - x p)) * ∏ p ∈ P \ A, (1 - x p) := by
    rw [sum_mul]
    refine sum_congr rfl fun E hE ↦ ?_
    rw [mem_powerset] at hE
    have hset : A \ E ∪ P \ A = P \ E := by
      ext p; simp only [mem_sdiff, mem_union]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨hAP h1, h2⟩
        · exact ⟨h1, fun h ↦ h2 (hE h)⟩
      · rintro ⟨h1, h2⟩; by_cases hA : p ∈ A
        · exact Or.inl ⟨hA, h2⟩
        · exact Or.inr ⟨h1, hA⟩
    have hdisj : Disjoint (A \ E) (P \ A) := by
      rw [disjoint_left]; intro p h1 h2
      exact (mem_sdiff.1 h2).2 (mem_sdiff.1 h1).1
    rw [mul_assoc, ← prod_union hdisj, hset]
  rw [this, ← h, one_mul]

/-- **The e-trick identity.** -/
theorem rhoF_split {q₁ q₂ k : ℕ} (h₁ : q₁ ≠ 0) (h₂ : q₂ ≠ 0) (hk : k ≠ 0) (z : ℂ)
    {Pall : Finset ℕ} (hPall : q₁.primeFactors ⊆ Pall) :
    rhoF (q₁ * q₂ * k) z = rhoF (q₁ * k) z *
      ∑ E ∈ Pall.powerset, if E ⊆ q₁.primeFactors then gE k q₂ E z else 0 := by
  set P := q₂.primeFactors \ k.primeFactors with hP
  set A := q₁.primeFactors ∩ P with hA
  have hsum : (∑ E ∈ Pall.powerset, if E ⊆ q₁.primeFactors then gE k q₂ E z else 0) =
      ∑ E ∈ A.powerset, (∏ p ∈ E, (p : ℂ) ^ (-z)) * ∏ p ∈ P \ E, (1 - (p : ℂ) ^ (-z)) := by
    rw [← sum_filter]
    unfold gE
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext E
    simp only [mem_filter, mem_powerset, hA, subset_inter_iff, hP]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1.trans hPall, h1⟩, h2⟩
  rw [hsum, sum_powerset_prod _ inter_subset_right]
  unfold rhoF
  have hpf : (q₁ * q₂ * k).primeFactors = (q₁ * k).primeFactors ∪ P \ A := by
    rw [show q₁ * q₂ * k = (q₁ * k) * q₂ by ring, Nat.primeFactors_mul (mul_ne_zero h₁ hk) h₂]
    ext p
    simp only [mem_union, mem_sdiff, hP, hA, mem_inter, Nat.primeFactors_mul h₁ hk]
    tauto
  rw [hpf, prod_union]
  rw [disjoint_left]
  intro p h1 h2
  simp only [mem_sdiff, hP, hA, mem_inter, Nat.primeFactors_mul h₁ hk, mem_union] at h1 h2
  tauto

/-! ### Size bounds -/

theorem norm_natCast_cpow_neg_le {p : ℕ} (hp : p ≠ 0) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖(p : ℂ) ^ (-z)‖ ≤ 1 := by
  rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hp), neg_re]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hp)
    (by linarith)

theorem norm_one_sub_cpow_le {p : ℕ} (hp : p ≠ 0) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖1 - (p : ℂ) ^ (-z)‖ ≤ 2 := by
  have := norm_natCast_cpow_neg_le hp hz
  calc ‖1 - (p : ℂ) ^ (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-z)‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith

theorem norm_rhoF_le (m : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖rhoF m z‖ ≤ 2 ^ #m.primeFactors := by
  unfold rhoF
  rw [norm_prod]
  calc ∏ p ∈ m.primeFactors, ‖1 - (p : ℂ) ^ (-z)‖ ≤ ∏ _p ∈ m.primeFactors, (2 : ℝ) :=
        prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun p hp ↦ norm_one_sub_cpow_le (Nat.prime_of_mem_primeFactors hp).ne_zero hz
    _ = 2 ^ #m.primeFactors := prod_const _

theorem norm_gE_le (k q : ℕ) (E : Finset ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖gE k q E z‖ ≤ if E ⊆ q.primeFactors then (2 : ℝ) ^ #q.primeFactors else 0 := by
  unfold gE
  split_ifs with h h'
  · rw [norm_mul, norm_prod, norm_prod]
    have hP : ∀ p ∈ q.primeFactors \ k.primeFactors, p ≠ 0 := fun p hp ↦
      (Nat.prime_of_mem_primeFactors (mem_sdiff.1 hp).1).ne_zero
    have h1 : ∏ p ∈ E, ‖(p : ℂ) ^ (-z)‖ ≤ 1 :=
      prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ norm_natCast_cpow_neg_le (hP p (h hp)) hz
    have h2 : ∏ p ∈ (q.primeFactors \ k.primeFactors) \ E, ‖1 - (p : ℂ) ^ (-z)‖ ≤
        2 ^ #q.primeFactors := by
      calc _ ≤ ∏ _p ∈ (q.primeFactors \ k.primeFactors) \ E, (2 : ℝ) :=
            prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
              fun p hp ↦ norm_one_sub_cpow_le (hP p (mem_sdiff.1 hp).1) hz
        _ = 2 ^ #((q.primeFactors \ k.primeFactors) \ E) := prod_const _
        _ ≤ 2 ^ #q.primeFactors := pow_le_pow_right₀ (by norm_num)
            (card_le_card (sdiff_subset.trans sdiff_subset))
    calc _ ≤ 1 * 2 ^ #q.primeFactors :=
          mul_le_mul h1 h2 (prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · exact absurd (h.trans sdiff_subset) h'
  · rw [norm_zero]; positivity
  · rw [norm_zero]

theorem two_pow_card_primeFactors_le {n : ℕ} (hn : n ≠ 0) :
    (2 : ℝ) ^ #n.primeFactors ≤ #n.divisors := by
  rw [card_divisors_eq_prod hn]
  push_cast
  calc (2 : ℝ) ^ #n.primeFactors = ∏ _p ∈ n.primeFactors, (2 : ℝ) := (prod_const _).symm
    _ ≤ ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
        refine prod_le_prod₀ (fun _ _ ↦ by norm_num) fun p hp ↦ ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have : 1 ≤ n.factorization p := by
          rw [Nat.mem_primeFactors] at hp
          exact (hpp.dvd_iff_one_le_factorization hn).1 hp.2.1
        have : (1 : ℝ) ≤ n.factorization p := by exact_mod_cast this
        linarith

/-! ### The bilinear bound -/

section bilinear

variable {ι : Type*} (I : Finset ι) (c : ι → ℕ × ℕ → ℂ) (nb : ι → ℝ) (P : Finset (ℕ × ℕ))
  (D : ℝ)

/-- A large-sieve bound for every weighting `ω` of the family:
`Σ_{p ∈ P} |Σ_x ω_x c_x(p)|² ≤ D Σ_x |ω_x|² ‖β_x‖²`. -/
def SieveHyp : Prop :=
  ∀ ω : ι → ℂ, ∑ p ∈ P, ‖∑ x ∈ I, ω x * c x p‖ ^ 2 ≤ D * ∑ x ∈ I, ‖ω x‖ ^ 2 * nb x

variable {I c nb P D}

theorem bilinear_bound (h : SieveHyp I c nb P D) {f : ℕ × ℕ → ℂ} (hf : ∀ p ∈ P, ‖f p‖ ≤ 1)
    (ω₁ ω₂ : ι → ℂ) :
    ‖∑ p ∈ P, f p * ((starRingEnd ℂ) (∑ x ∈ I, ω₁ x * c x p) * ∑ x ∈ I, ω₂ x * c x p)‖ ≤
      D / 2 * (∑ x ∈ I, ‖ω₁ x‖ ^ 2 * nb x + ∑ x ∈ I, ‖ω₂ x‖ ^ 2 * nb x) := by
  refine (norm_sum_le _ _).trans ?_
  have hp : ∀ p ∈ P, ‖f p * ((starRingEnd ℂ) (∑ x ∈ I, ω₁ x * c x p) * ∑ x ∈ I, ω₂ x * c x p)‖ ≤
      (‖∑ x ∈ I, ω₁ x * c x p‖ ^ 2 + ‖∑ x ∈ I, ω₂ x * c x p‖ ^ 2) / 2 := by
    intro p hpP
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have h1 := hf p hpP
    set u := ‖∑ x ∈ I, ω₁ x * c x p‖
    set v := ‖∑ x ∈ I, ω₂ x * c x p‖
    have hu : 0 ≤ u := norm_nonneg _
    have hv : 0 ≤ v := norm_nonneg _
    have : u * v ≤ (u ^ 2 + v ^ 2) / 2 := by nlinarith [sq_nonneg (u - v)]
    calc ‖f p‖ * (u * v) ≤ 1 * (u * v) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := by linarith
  refine (sum_le_sum hp).trans ?_
  rw [← sum_div, sum_add_distrib]
  have h1 := h ω₁
  have h2 := h ω₂
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  nlinarith

/-- **The e-trick bound.** -/
theorem etrick_bound (h : SieveHyp I c nb P D) (hD : 0 ≤ D) (hnb : ∀ x ∈ I, 0 ≤ nb x)
    {q : ι → ℕ} (hq : ∀ x ∈ I, q x ≠ 0) {k : ℕ} (hk : k ≠ 0) {z : ℂ} (hz : 0 ≤ z.re)
    {f : ℕ × ℕ → ℂ} (hf : ∀ p ∈ P, ‖f p‖ ≤ 1) :
    ‖∑ p ∈ P, f p * ∑ x₁ ∈ I, ∑ x₂ ∈ I,
        (starRingEnd ℂ) (c x₁ p) * c x₂ p * rhoF (q x₁ * q x₂ * k) z‖ ≤
      D * ∑ x ∈ I, (#(q x).divisors : ℝ) * (#(q x * k).divisors : ℝ) ^ 2 * nb x := by
  classical
  set Pall := I.biUnion fun x ↦ (q x).primeFactors with hPall
  have hsub : ∀ x ∈ I, (q x).primeFactors ⊆ Pall := fun x hx ↦ subset_biUnion_of_mem (fun x ↦ (q x).primeFactors) hx
  set ω₁ : Finset ℕ → ι → ℂ := fun E x ↦
    if E ⊆ (q x).primeFactors then (starRingEnd ℂ) (rhoF (q x * k) z) else 0 with hω₁
  set ω₂ : Finset ℕ → ι → ℂ := fun E x ↦ gE k (q x) E z with hω₂
  -- the identity
  have hid : ∀ p, ∑ x₁ ∈ I, ∑ x₂ ∈ I,
      (starRingEnd ℂ) (c x₁ p) * c x₂ p * rhoF (q x₁ * q x₂ * k) z =
      ∑ E ∈ Pall.powerset, (starRingEnd ℂ) (∑ x ∈ I, ω₁ E x * c x p) *
        ∑ x ∈ I, ω₂ E x * c x p := by
    intro p
    have k1 : ∑ x₁ ∈ I, ∑ x₂ ∈ I,
        (starRingEnd ℂ) (c x₁ p) * c x₂ p * rhoF (q x₁ * q x₂ * k) z =
        ∑ x₁ ∈ I, ∑ x₂ ∈ I, ∑ E ∈ Pall.powerset,
          (starRingEnd ℂ) (ω₁ E x₁ * c x₁ p) * (ω₂ E x₂ * c x₂ p) := by
      refine sum_congr rfl fun x₁ hx₁ ↦ sum_congr rfl fun x₂ hx₂ ↦ ?_
      rw [rhoF_split (hq x₁ hx₁) (hq x₂ hx₂) hk z (hsub x₁ hx₁), ← mul_assoc, Finset.mul_sum]
      refine sum_congr rfl fun E _ ↦ ?_
      simp only [hω₁, hω₂]
      split_ifs
      · simp only [map_mul, Complex.conj_conj]; ring
      · simp
    have k2 : ∑ E ∈ Pall.powerset, (starRingEnd ℂ) (∑ x ∈ I, ω₁ E x * c x p) *
        ∑ x ∈ I, ω₂ E x * c x p = ∑ x₁ ∈ I, ∑ x₂ ∈ I, ∑ E ∈ Pall.powerset,
          (starRingEnd ℂ) (ω₁ E x₁ * c x₁ p) * (ω₂ E x₂ * c x₂ p) := by
      have : ∀ E ∈ Pall.powerset, (starRingEnd ℂ) (∑ x ∈ I, ω₁ E x * c x p) *
          ∑ x ∈ I, ω₂ E x * c x p = ∑ x₁ ∈ I, ∑ x₂ ∈ I,
            (starRingEnd ℂ) (ω₁ E x₁ * c x₁ p) * (ω₂ E x₂ * c x₂ p) := fun E _ ↦ by
        rw [map_sum, sum_mul_sum]
      rw [sum_congr rfl this, sum_comm]
      exact sum_congr rfl fun x₁ _ ↦ sum_comm
    rw [k1, k2]
  -- bounds on the weights
  have hb₁ : ∀ E, ∀ x ∈ I, ‖ω₁ E x‖ ^ 2 ≤
      (if E ⊆ (q x).primeFactors then (4 : ℝ) ^ #(q x * k).primeFactors else 0) := by
    intro E x _
    simp only [hω₁]
    split_ifs
    · calc ‖(starRingEnd ℂ) (rhoF (q x * k) z)‖ ^ 2 = ‖rhoF (q x * k) z‖ ^ 2 := by
            rw [Complex.norm_conj]
        _ ≤ ((2 : ℝ) ^ #(q x * k).primeFactors) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_rhoF_le _ hz) 2
        _ = (4 : ℝ) ^ #(q x * k).primeFactors := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_right_comm]
    · simp
  have hb₂ : ∀ E, ∀ x ∈ I, ‖ω₂ E x‖ ^ 2 ≤
      (if E ⊆ (q x).primeFactors then (4 : ℝ) ^ #(q x * k).primeFactors else 0) := by
    intro E x hx
    have := norm_gE_le k (q x) E hz
    simp only [hω₂]
    split_ifs at this ⊢ with hE
    · have hpf : #(q x).primeFactors ≤ #(q x * k).primeFactors := by
        refine card_le_card ?_
        rw [Nat.primeFactors_mul (hq x hx) hk]; exact subset_union_left
      calc ‖gE k (q x) E z‖ ^ 2 ≤ ((2 : ℝ) ^ #(q x).primeFactors) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = (4 : ℝ) ^ #(q x).primeFactors := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (4 : ℝ) ^ #(q x * k).primeFactors := pow_le_pow_right₀ (by norm_num) hpf
    · have : ‖gE k (q x) E z‖ = 0 := le_antisymm this (norm_nonneg _)
      rw [this]; norm_num
  -- count of `E`
  have hcount : ∀ x ∈ I, ∑ E ∈ Pall.powerset,
      (if E ⊆ (q x).primeFactors then (4 : ℝ) ^ #(q x * k).primeFactors else 0) =
      2 ^ #(q x).primeFactors * 4 ^ #(q x * k).primeFactors := by
    intro x hx
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : Pall.powerset.filter (fun E ↦ E ⊆ (q x).primeFactors) = (q x).primeFactors.powerset := by
      ext E; simp only [mem_filter, mem_powerset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans (hsub x hx), h⟩⟩
    rw [this, card_powerset]; push_cast; ring
  -- assemble
  have hswap : ∑ p ∈ P, f p * ∑ x₁ ∈ I, ∑ x₂ ∈ I,
      (starRingEnd ℂ) (c x₁ p) * c x₂ p * rhoF (q x₁ * q x₂ * k) z =
      ∑ E ∈ Pall.powerset, ∑ p ∈ P, f p * ((starRingEnd ℂ) (∑ x ∈ I, ω₁ E x * c x p) *
        ∑ x ∈ I, ω₂ E x * c x p) := by
    rw [sum_comm]
    exact sum_congr rfl fun p _ ↦ by rw [hid p, Finset.mul_sum]
  rw [hswap]
  refine (norm_sum_le _ _).trans ?_
  have hE : ∀ E ∈ Pall.powerset, ‖∑ p ∈ P, f p * ((starRingEnd ℂ) (∑ x ∈ I, ω₁ E x * c x p) *
      ∑ x ∈ I, ω₂ E x * c x p)‖ ≤ D / 2 * (2 * ∑ x ∈ I,
        (if E ⊆ (q x).primeFactors then (4 : ℝ) ^ #(q x * k).primeFactors else 0) * nb x) := by
    intro E _
    refine (bilinear_bound h hf (ω₁ E) (ω₂ E)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [two_mul]
    exact add_le_add (sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right (hb₁ E x hx) (hnb x hx))
      (sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right (hb₂ E x hx) (hnb x hx))
  refine (sum_le_sum hE).trans ?_
  rw [← mul_sum]
  have e : ∑ E ∈ Pall.powerset, 2 * ∑ x ∈ I,
      (if E ⊆ (q x).primeFactors then (4 : ℝ) ^ #(q x * k).primeFactors else 0) * nb x =
      2 * ∑ x ∈ I, (2 ^ #(q x).primeFactors * 4 ^ #(q x * k).primeFactors) * nb x := by
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun x hx ↦ ?_
    rw [← sum_mul, hcount x hx]
  rw [e, ← mul_assoc, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx ↦ ?_) hD
  refine mul_le_mul_of_nonneg_right ?_ (hnb x hx)
  have h1 := two_pow_card_primeFactors_le (hq x hx)
  have h2 := two_pow_card_primeFactors_le (mul_ne_zero (hq x hx) hk)
  have h4 : (4 : ℝ) ^ #(q x * k).primeFactors = ((2 : ℝ) ^ #(q x * k).primeFactors) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_right_comm]
  rw [h4]
  exact mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 2) (by positivity) (by positivity)

end bilinear

end Young.Hybrid
