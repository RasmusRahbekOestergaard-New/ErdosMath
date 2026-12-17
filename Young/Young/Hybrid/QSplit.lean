/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# The local splitting of a pair of moduli (Theorem 1.5, stage C: Definition 4.10)

For `q₁, q₂ ≥ 1` and a prime `p` write `v₁ = v_p(q₁)`, `v₂ = v_p(q₂)`. Definition 4.10 splits
`q₁ = q₁' q₁⁺ q₁⁻ r` by the local type of each prime of `q₁`:

* `q₁'` (`qO q₁ q₂`): the primes with `v₂ = 0`;
* `q₁⁺` (`qP q₁ q₂`): the primes with `0 < v₂ < v₁`;
* `q₁⁻` (`qM q₁ q₂`): the primes with `v₁ < v₂`;
* `r` (`qR q₁ q₂`): the primes with `v₁ = v₂`,

and symmetrically for `q₂`. The *outer tuple* is `(q₁⁺, q₁⁻, q₂⁺, q₂⁻, r)`; with
`X₁ = q₁⁺ q₁⁻ r` and `X₂ = q₂⁺ q₂⁻ r` we have `qᵢ = qᵢ' Xᵢ`.

The main result `sum_pairs_split` re-indexes a double sum over `(q₁, q₂)` as a sum over outer
tuples `o` and over pairs `(a, b)` with `(a, X₁X₂) = (b, X₁X₂) = (a, b) = 1`, via
`(q₁, q₂) = (a X₁, b X₂)`. The only coupling between `a` and `b` left is `(a, b) = 1`.
-/

open Finset

namespace Young.Hybrid

/-- The part of `n` made of the primes satisfying `S`. -/
noncomputable def fpart (n : ℕ) (S : ℕ → Prop) : ℕ :=
  open scoped Classical in (n.factorization.filter S).prod (· ^ ·)

open scoped Classical in
theorem factorization_fpart (n : ℕ) (S : ℕ → Prop) (p : ℕ) :
    (fpart n S).factorization p = if S p then n.factorization p else 0 := by
  classical
  unfold fpart
  rw [Nat.factorization_prod_pow_eq_self_of_le_factorization
    (n := n) (f := n.factorization.filter S) (Finsupp.le_def.2 fun p ↦ by rw [Finsupp.filter_apply]; split_ifs <;> omega)]
  rw [Finsupp.filter_apply]

theorem fpart_ne_zero (n : ℕ) (S : ℕ → Prop) : fpart n S ≠ 0 := by
  classical
  unfold fpart
  rw [Finsupp.prod]
  refine prod_ne_zero_iff.2 fun p hp ↦ pow_ne_zero _ ?_
  have := Finsupp.support_filter (f := n.factorization) S ▸ hp
  rw [mem_filter, Nat.support_factorization] at this
  exact (Nat.prime_of_mem_primeFactors this.1).ne_zero

theorem coprime_iff_factorization {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.Coprime a b ↔ ∀ p, a.factorization p = 0 ∨ b.factorization p = 0 := by
  constructor
  · intro h p
    by_cases hp : p.Prime
    · by_contra hc
      push_neg at hc
      have h1 := (hp.dvd_iff_one_le_factorization ha).2 (Nat.one_le_iff_ne_zero.2 hc.1)
      have h2 := (hp.dvd_iff_one_le_factorization hb).2 (Nat.one_le_iff_ne_zero.2 hc.2)
      exact hp.one_lt.ne' (Nat.dvd_one.1 (h ▸ Nat.dvd_gcd h1 h2))
    · simp [hp]
  · intro h
    refine Nat.coprime_of_dvd fun k hk hka hkb ↦ ?_
    have h1 := (hk.dvd_iff_one_le_factorization ha).1 hka
    have h2 := (hk.dvd_iff_one_le_factorization hb).1 hkb
    rcases h k with h' | h' <;> omega

/-- `q₁'`: the primes of `q₁` not dividing `q₂`. -/
noncomputable def qO (q₁ q₂ : ℕ) : ℕ := fpart q₁ fun p ↦ q₂.factorization p = 0
/-- `q₁⁺`: the primes with `0 < v₂ < v₁`. -/
noncomputable def qP (q₁ q₂ : ℕ) : ℕ :=
  fpart q₁ fun p ↦ 0 < q₂.factorization p ∧ q₂.factorization p < q₁.factorization p
/-- `q₁⁻`: the primes with `v₁ < v₂`. -/
noncomputable def qM (q₁ q₂ : ℕ) : ℕ := fpart q₁ fun p ↦ q₁.factorization p < q₂.factorization p
/-- `r`: the primes with `v₁ = v₂`. -/
noncomputable def qR (q₁ q₂ : ℕ) : ℕ := fpart q₁ fun p ↦ q₁.factorization p = q₂.factorization p

/-- The outer tuple `(q₁⁺, q₁⁻, q₂⁺, q₂⁻, r)`. -/
noncomputable def outer (q₁ q₂ : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (qP q₁ q₂, qM q₁ q₂, qP q₂ q₁, qM q₂ q₁, qR q₁ q₂)

/-- `X₁ = q₁⁺ q₁⁻ r`. -/
def oX₁ (o : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := o.1 * o.2.1 * o.2.2.2.2
/-- `X₂ = q₂⁺ q₂⁻ r`. -/
def oX₂ (o : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := o.2.2.1 * o.2.2.2.1 * o.2.2.2.2

section valuations

variable {q₁ q₂ : ℕ} (p : ℕ)

theorem fac_qO : (qO q₁ q₂).factorization p =
    if q₂.factorization p = 0 then q₁.factorization p else 0 := by
  unfold qO; convert factorization_fpart _ _ p
theorem fac_qP : (qP q₁ q₂).factorization p =
    if 0 < q₂.factorization p ∧ q₂.factorization p < q₁.factorization p
    then q₁.factorization p else 0 := by
  unfold qP; convert factorization_fpart _ _ p
theorem fac_qM : (qM q₁ q₂).factorization p =
    if q₁.factorization p < q₂.factorization p then q₁.factorization p else 0 := by
  unfold qM; convert factorization_fpart _ _ p
theorem fac_qR : (qR q₁ q₂).factorization p =
    if q₁.factorization p = q₂.factorization p then q₁.factorization p else 0 := by
  unfold qR; convert factorization_fpart _ _ p

end valuations

theorem qO_ne_zero (q₁ q₂ : ℕ) : qO q₁ q₂ ≠ 0 := fpart_ne_zero _ _
theorem qP_ne_zero (q₁ q₂ : ℕ) : qP q₁ q₂ ≠ 0 := fpart_ne_zero _ _
theorem qM_ne_zero (q₁ q₂ : ℕ) : qM q₁ q₂ ≠ 0 := fpart_ne_zero _ _
theorem qR_ne_zero (q₁ q₂ : ℕ) : qR q₁ q₂ ≠ 0 := fpart_ne_zero _ _

theorem oX₁_outer_ne_zero (q₁ q₂ : ℕ) : oX₁ (outer q₁ q₂) ≠ 0 := by
  simp only [oX₁, outer]
  exact mul_ne_zero (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _)

theorem oX₂_outer_ne_zero (q₁ q₂ : ℕ) : oX₂ (outer q₁ q₂) ≠ 0 := by
  simp only [oX₂, outer]
  exact mul_ne_zero (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _)

theorem fac_oX₁ {q₁ q₂ : ℕ} (p : ℕ) : (oX₁ (outer q₁ q₂)).factorization p =
    if 0 < q₂.factorization p then q₁.factorization p else 0 := by
  simp only [oX₁, outer]
  rw [Nat.factorization_mul (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _),
    Nat.factorization_mul (qP_ne_zero _ _) (qM_ne_zero _ _)]
  simp only [Finsupp.add_apply, fac_qP, fac_qM, fac_qR]
  split_ifs <;> omega

theorem fac_oX₂ {q₁ q₂ : ℕ} (p : ℕ) : (oX₂ (outer q₁ q₂)).factorization p =
    if 0 < q₁.factorization p then q₂.factorization p else 0 := by
  simp only [oX₂, outer]
  rw [Nat.factorization_mul (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _),
    Nat.factorization_mul (qP_ne_zero _ _) (qM_ne_zero _ _)]
  simp only [Finsupp.add_apply, fac_qP, fac_qM, fac_qR]
  split_ifs <;> omega

/-- `q₁ = q₁' X₁`. -/
theorem qO_mul_oX₁ {q₁ q₂ : ℕ} (h₁ : q₁ ≠ 0) : qO q₁ q₂ * oX₁ (outer q₁ q₂) = q₁ := by
  refine Nat.eq_of_factorization_eq (mul_ne_zero (qO_ne_zero _ _) (oX₁_outer_ne_zero _ _)) h₁
    fun p ↦ ?_
  rw [Nat.factorization_mul (qO_ne_zero _ _) (oX₁_outer_ne_zero _ _), Finsupp.add_apply,
    fac_qO, fac_oX₁]
  split_ifs <;> omega

/-- `q₂ = q₂' X₂`. -/
theorem qO_mul_oX₂ {q₁ q₂ : ℕ} (h₂ : q₂ ≠ 0) : qO q₂ q₁ * oX₂ (outer q₁ q₂) = q₂ := by
  refine Nat.eq_of_factorization_eq (mul_ne_zero (qO_ne_zero _ _) (oX₂_outer_ne_zero _ _)) h₂
    fun p ↦ ?_
  rw [Nat.factorization_mul (qO_ne_zero _ _) (oX₂_outer_ne_zero _ _), Finsupp.add_apply,
    fac_qO, fac_oX₂]
  split_ifs <;> omega

theorem coprime_qO_X {q₁ q₂ : ℕ} :
    Nat.Coprime (qO q₁ q₂) (oX₁ (outer q₁ q₂) * oX₂ (outer q₁ q₂)) := by
  rw [coprime_iff_factorization (qO_ne_zero _ _)
    (mul_ne_zero (oX₁_outer_ne_zero _ _) (oX₂_outer_ne_zero _ _))]
  intro p
  rw [Nat.factorization_mul (oX₁_outer_ne_zero _ _) (oX₂_outer_ne_zero _ _), Finsupp.add_apply,
    fac_qO, fac_oX₁, fac_oX₂]
  split_ifs <;> omega

theorem coprime_qO_X' {q₁ q₂ : ℕ} :
    Nat.Coprime (qO q₂ q₁) (oX₁ (outer q₁ q₂) * oX₂ (outer q₁ q₂)) := by
  rw [coprime_iff_factorization (qO_ne_zero _ _)
    (mul_ne_zero (oX₁_outer_ne_zero _ _) (oX₂_outer_ne_zero _ _))]
  intro p
  rw [Nat.factorization_mul (oX₁_outer_ne_zero _ _) (oX₂_outer_ne_zero _ _), Finsupp.add_apply,
    fac_qO, fac_oX₁, fac_oX₂]
  split_ifs <;> omega

theorem coprime_qO_qO {q₁ q₂ : ℕ} : Nat.Coprime (qO q₁ q₂) (qO q₂ q₁) := by
  rw [coprime_iff_factorization (qO_ne_zero _ _) (qO_ne_zero _ _)]
  intro p
  rw [fac_qO, fac_qO]
  split_ifs <;> omega

/-- **The fibres of the outer tuple**: if `(a, X₁X₂) = (b, X₁X₂) = (a, b) = 1`, then
`(a X₁, b X₂)` has the same outer tuple as `(q₁, q₂)`, and its coprime parts are `a` and `b`. -/
theorem outer_mul {q₁ q₂ a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hax : Nat.Coprime a (oX₁ (outer q₁ q₂) * oX₂ (outer q₁ q₂)))
    (hbx : Nat.Coprime b (oX₁ (outer q₁ q₂) * oX₂ (outer q₁ q₂))) (hab : Nat.Coprime a b) :
    outer (a * oX₁ (outer q₁ q₂)) (b * oX₂ (outer q₁ q₂)) = outer q₁ q₂ ∧
      qO (a * oX₁ (outer q₁ q₂)) (b * oX₂ (outer q₁ q₂)) = a ∧
      qO (b * oX₂ (outer q₁ q₂)) (a * oX₁ (outer q₁ q₂)) = b := by
  have hX₁ := oX₁_outer_ne_zero q₁ q₂
  have hX₂ := oX₂_outer_ne_zero q₁ q₂
  have hX := mul_ne_zero hX₁ hX₂
  rw [coprime_iff_factorization ha hX] at hax
  rw [coprime_iff_factorization hb hX] at hbx
  rw [coprime_iff_factorization ha hb] at hab
  have v₁ : ∀ p, (a * oX₁ (outer q₁ q₂)).factorization p =
      a.factorization p + if 0 < q₂.factorization p then q₁.factorization p else 0 := fun p ↦ by
    rw [Nat.factorization_mul ha hX₁, Finsupp.add_apply, fac_oX₁]
  have v₂ : ∀ p, (b * oX₂ (outer q₁ q₂)).factorization p =
      b.factorization p + if 0 < q₁.factorization p then q₂.factorization p else 0 := fun p ↦ by
    rw [Nat.factorization_mul hb hX₂, Finsupp.add_apply, fac_oX₂]
  have hx : ∀ p, (oX₁ (outer q₁ q₂) * oX₂ (outer q₁ q₂)).factorization p =
      (if 0 < q₂.factorization p then q₁.factorization p else 0) +
        (if 0 < q₁.factorization p then q₂.factorization p else 0) := fun p ↦ by
    rw [Nat.factorization_mul hX₁ hX₂, Finsupp.add_apply, fac_oX₁, fac_oX₂]
  generalize oX₁ (outer q₁ q₂) = X₁ at *
  generalize oX₂ (outer q₁ q₂) = X₂ at *
  refine ⟨?_, ?_, ?_⟩
  · simp only [outer, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · refine Nat.eq_of_factorization_eq (fpart_ne_zero _ _) (fpart_ne_zero _ _) fun p ↦ ?_
      simp only [fac_qO, fac_qP, fac_qM, fac_qR, v₁, v₂] at *
      have h1 := hax p; have h2 := hbx p; have h3 := hab p
      rw [hx] at h1 h2
      split_ifs at * <;> omega
  · refine Nat.eq_of_factorization_eq (fpart_ne_zero _ _) ha fun p ↦ ?_
    simp only [fac_qO, fac_qP, fac_qM, fac_qR, v₁, v₂] at *
    have h1 := hax p; have h2 := hbx p; have h3 := hab p
    rw [hx] at h1 h2
    split_ifs at * <;> omega
  · refine Nat.eq_of_factorization_eq (fpart_ne_zero _ _) hb fun p ↦ ?_
    simp only [fac_qO, fac_qP, fac_qM, fac_qR, v₁, v₂] at *
    have h1 := hax p; have h2 := hbx p; have h3 := hab p
    rw [hx] at h1 h2
    split_ifs at * <;> omega

/-- The admissible inner pairs `(a, b)` over an outer tuple `o`. -/
def validInner (A B : Finset ℕ) (o : ℕ × ℕ × ℕ × ℕ × ℕ) (x : ℕ × ℕ) : Prop :=
  x.1 * oX₁ o ∈ A ∧ x.2 * oX₂ o ∈ B ∧ Nat.Coprime x.1 (oX₁ o * oX₂ o) ∧
    Nat.Coprime x.2 (oX₁ o * oX₂ o) ∧ Nat.Coprime x.1 x.2

open scoped Classical in
/-- **Definition 4.10 as a re-indexing**:
`Σ_{q₁ ∈ A} Σ_{q₂ ∈ B} F(q₁, q₂) = Σ_o Σ_{(a, b) admissible} F(a X₁(o), b X₂(o))`. -/
theorem sum_pairs_split {M : Type*} [AddCommMonoid M] (A B : Finset ℕ) (hA : 0 ∉ A)
    (hB : 0 ∉ B) (F : ℕ → ℕ → M) :
    ∑ q₁ ∈ A, ∑ q₂ ∈ B, F q₁ q₂ =
      ∑ o ∈ (A ×ˢ B).image (fun x ↦ outer x.1 x.2),
        ∑ x ∈ (Icc 1 (A.sup id) ×ˢ Icc 1 (B.sup id)).filter (validInner A B o),
          F (x.1 * oX₁ o) (x.2 * oX₂ o) := by
  rw [← sum_product' (f := F)]
  have hmaps : ∀ x ∈ A ×ˢ B, (fun x : ℕ × ℕ ↦ outer x.1 x.2) x ∈
      (A ×ˢ B).image (fun x ↦ outer x.1 x.2) := fun x hx ↦ mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun o ho ↦ ?_
  obtain ⟨⟨q₁, q₂⟩, h0, rfl⟩ := mem_image.1 ho
  rw [mem_product] at h0
  refine sum_nbij' (fun x ↦ (qO x.1 x.2, qO x.2 x.1))
    (fun y ↦ (y.1 * oX₁ (outer q₁ q₂), y.2 * oX₂ (outer q₁ q₂))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x₁, x₂⟩ hx
    rw [mem_filter, mem_product] at hx
    obtain ⟨⟨hx₁, hx₂⟩, ho'⟩ := hx
    simp only at ho' ⊢
    have h₁ : x₁ ≠ 0 := fun h ↦ hA (h ▸ hx₁)
    have h₂ : x₂ ≠ 0 := fun h ↦ hB (h ▸ hx₂)
    rw [← ho']
    have e₁ := qO_mul_oX₁ (q₂ := x₂) h₁
    have e₂ := qO_mul_oX₂ (q₁ := x₁) h₂
    have l₁ : qO x₁ x₂ ≤ A.sup id := by
      calc qO x₁ x₂ ≤ x₁ := Nat.le_of_dvd (Nat.pos_of_ne_zero h₁) ⟨_, e₁.symm⟩
        _ ≤ A.sup id := le_sup (f := id) hx₁
    have l₂ : qO x₂ x₁ ≤ B.sup id := by
      calc qO x₂ x₁ ≤ x₂ := Nat.le_of_dvd (Nat.pos_of_ne_zero h₂) ⟨_, e₂.symm⟩
        _ ≤ B.sup id := le_sup (f := id) hx₂
    rw [mem_filter, mem_product, mem_Icc, mem_Icc]
    refine ⟨⟨⟨Nat.one_le_iff_ne_zero.2 (qO_ne_zero _ _), l₁⟩,
      ⟨Nat.one_le_iff_ne_zero.2 (qO_ne_zero _ _), l₂⟩⟩, ?_, ?_, coprime_qO_X, coprime_qO_X',
      coprime_qO_qO⟩
    · simp only; rw [e₁]; exact hx₁
    · simp only; rw [e₂]; exact hx₂
  · rintro ⟨y₁, y₂⟩ hy
    rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hy
    obtain ⟨⟨⟨hy₁, -⟩, ⟨hy₂, -⟩⟩, hA', hB', hc₁, hc₂, hc⟩ := hy
    rw [mem_filter, mem_product]
    exact ⟨⟨hA', hB'⟩, (outer_mul (by omega) (by omega) hc₁ hc₂ hc).1⟩
  · rintro ⟨x₁, x₂⟩ hx
    rw [mem_filter, mem_product] at hx
    obtain ⟨⟨hx₁, hx₂⟩, ho'⟩ := hx
    simp only at ho' ⊢
    rw [← ho', qO_mul_oX₁ (fun h ↦ hA (h ▸ hx₁)), qO_mul_oX₂ (fun h ↦ hB (h ▸ hx₂))]
  · rintro ⟨y₁, y₂⟩ hy
    rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hy
    obtain ⟨⟨⟨hy₁, -⟩, ⟨hy₂, -⟩⟩, -, -, hc₁, hc₂, hc⟩ := hy
    obtain ⟨-, e₁, e₂⟩ := outer_mul (by omega) (by omega) hc₁ hc₂ hc
    simp only [e₁, e₂]
  · rintro ⟨x₁, x₂⟩ hx
    rw [mem_filter, mem_product] at hx
    obtain ⟨⟨hx₁, hx₂⟩, ho'⟩ := hx
    simp only at ho' ⊢
    rw [← ho', qO_mul_oX₁ (fun h ↦ hA (h ▸ hx₁)), qO_mul_oX₂ (fun h ↦ hB (h ▸ hx₂))]

end Young.Hybrid
