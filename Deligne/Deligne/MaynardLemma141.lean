module

public import Deligne.Prop611a

/-!
# The Deligne input of Song–Yue's Lemma 2.37: Maynard, *Large moduli III*, Lemma 14.1

Song–Yue's Lemma 2.37 (three smooth factors with a prescribed divisor) is Maynard's
Proposition 5.4 in *Primes in arithmetic progressions to large moduli III* (arXiv:2006.08250).
Maynard proves it in §14. The only input from Deligne's theory there is Lemma 14.1: with

  Kl₃(b; q) := q⁻¹ ∑_{b₁, b₂, b₃ ∈ ℤ/qℤ, b₁b₂b₃ = b} e((b₁ + b₂ + b₃)/q),

for every prime `p`,

  ∑_{b ∈ 𝔽_p^×} e(c₁b/p) Kl₃(b; p) conj(Kl₃(c₂b; p)) ≪ p^{1/2}

unless `c₁ ≡ 0` and `c₂ ≡ 1 (mod p)`. Maynard proves it by citing Polymath8a, Proposition 6.11.
The rest of §14 uses the Weil bound (his Lemma 10.4), the Chinese remainder theorem and
elementary analysis. When a prime divides only one of the two moduli, the proof of Lemma 14.5
meets a single twisted sum `∑_b e(ℓb/p) Kl₃(cb; p)`, which is (6.11), proved here as
`polymath8aProp611a`.

This file states Lemma 14.1 as `MaynardLemma141` with Maynard's normalisation and proves it from
Polymath8a's (6.12) (`Polymath8aProp611b`) together with (6.11). So the Deligne input of
Lemma 2.37 is already contained in `Polymath8aDeligneInputs`.
-/

@[expose] public section

namespace Deligne

open ZMod

variable {p : ℕ} [hp : Fact p.Prime]

/-- Maynard's normalised hyper-Kloosterman sum
`Kl₃(b; p) = p⁻¹ ∑_{b₁ b₂ b₃ = b} e((b₁ + b₂ + b₃)/p)`, the sum over all of `(ℤ/pℤ)³`. -/
noncomputable def maynardKl3 (p : ℕ) [Fact p.Prime] (b : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ b₁ : ZMod p, ∑ b₂ : ZMod p, ∑ b₃ : ZMod p,
    if b₁ * b₂ * b₃ = b then stdAddChar (b₁ + b₂ + b₃) else 0

/-- **Maynard, *Large moduli III*, Lemma 14.1**: for every prime `p` and `c₁, c₂` with
`c₁ ≠ 0` or `c₂ ≠ 1`, `|∑_{b ≠ 0} e(c₁b/p) Kl₃(b; p) conj(Kl₃(c₂b; p))| ≤ C √p`. -/
def MaynardLemma141 : Prop :=
  ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime] (c₁ c₂ : ZMod p), (c₁ ≠ 0 ∨ c₂ ≠ 1) →
    ‖∑ b : (ZMod p)ˣ, stdAddChar (c₁ * (b : ZMod p)) * maynardKl3 p b *
        starRingEnd ℂ (maynardKl3 p (c₂ * (b : ZMod p)))‖ ≤ C * Real.sqrt p

/-- A sum over `ZMod p` of a function vanishing at `0` is the sum over units. -/
lemma sum_ite_zero_eq_sum_units (g : ZMod p → ℂ) :
    (∑ t : ZMod p, if t = 0 then 0 else g t) = ∑ u : (ZMod p)ˣ, g u := by
  have h : ∀ t : ZMod p, (if t = 0 then 0 else g t) = g t - if t = 0 then g 0 else 0 := by
    intro t
    by_cases ht : t = 0
    · simp [ht]
    · simp [ht]
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact (sum_units_eq_sum_sub g).symm

/-- On units, Maynard's `Kl₃` is `normKl3`. -/
lemma maynardKl3_eq_normKl3 {b : ZMod p} (hb : b ≠ 0) : maynardKl3 p b = normKl3 p b := by
  unfold maynardKl3 normKl3 hyperKloosterman3
  congr 1
  have hinner : ∀ b₁ b₂ : ZMod p, (∑ b₃ : ZMod p,
      if b₁ * b₂ * b₃ = b then stdAddChar (b₁ + b₂ + b₃) else 0) =
      if b₁ = 0 then 0 else if b₂ = 0 then 0 else
        stdAddChar (b₁ + b₂ + b * (b₁ * b₂)⁻¹) := by
    intro b₁ b₂
    by_cases h0 : b₁ * b₂ = 0
    · have : b₁ = 0 ∨ b₂ = 0 := mul_eq_zero.mp h0
      rw [show (if b₁ = 0 then (0 : ℂ) else if b₂ = 0 then 0 else
          stdAddChar (b₁ + b₂ + b * (b₁ * b₂)⁻¹)) = 0 by rcases this with h | h <;> simp [h]]
      refine Finset.sum_eq_zero fun b₃ _ => ?_
      rw [h0, zero_mul]
      exact ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hb))
    · have h1 : b₁ ≠ 0 := left_ne_zero_of_mul h0
      have h2 : b₂ ≠ 0 := right_ne_zero_of_mul h0
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
      rw [Finset.sum_eq_single (b * (b₁ * b₂)⁻¹)]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by
          rw [mul_comm b, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]))]
      · intro b₃ _ hne
        refine ite_eq_right_of_eq_false _ _ (eq_false fun h => hne ?_)
        rw [← h, mul_comm (b₁ * b₂) b₃, mul_assoc, mul_inv_cancel₀ h0, mul_one]
      · simp
  simp_rw [hinner]
  have houter : ∀ b₁ : ZMod p, (∑ b₂ : ZMod p, if b₁ = 0 then (0 : ℂ) else if b₂ = 0 then 0 else
      stdAddChar (b₁ + b₂ + b * (b₁ * b₂)⁻¹)) = if b₁ = 0 then 0 else
      ∑ y : (ZMod p)ˣ, stdAddChar (b₁ + (y : ZMod p) + b * (b₁ * (y : ZMod p))⁻¹) := by
    intro b₁
    by_cases h1 : b₁ = 0
    · simp [h1]
    · simp only [h1, ite_false]
      exact sum_ite_zero_eq_sum_units (fun b₂ => stdAddChar (b₁ + b₂ + b * (b₁ * b₂)⁻¹))
  simp_rw [houter]
  rw [sum_ite_zero_eq_sum_units]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Units.val_inv_eq_inv_val, Units.val_mul]

/-- The value at `0`: `∑_{b₁ b₂ b₃ = 0} e((b₁ + b₂ + b₃)/p) = 1`, so `Kl₃(0; p) = p⁻¹`. -/
lemma maynardKl3_zero : maynardKl3 p 0 = (p : ℂ)⁻¹ := by
  unfold maynardKl3
  have hall : (∑ b₁ : ZMod p, ∑ b₂ : ZMod p, ∑ b₃ : ZMod p,
      stdAddChar (b₁ + b₂ + b₃)) = 0 := by
    have h0 : ∑ t : ZMod p, stdAddChar t = 0 := by
      simpa using AddChar.sum_mulShift (ψ := stdAddChar) 1 (ZMod.isPrimitive_stdAddChar p)
    simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, h0]
    simp
  have hunits : (∑ b₁ : ZMod p, ∑ b₂ : ZMod p, ∑ b₃ : ZMod p,
      if b₁ * b₂ * b₃ = 0 then 0 else stdAddChar (b₁ + b₂ + b₃)) = -1 := by
    have h3 := sum_ite_zero_eq_sum_units (p := p) (fun t => stdAddChar t)
    have : ∀ b₁ b₂ b₃ : ZMod p, (if b₁ * b₂ * b₃ = 0 then 0 else stdAddChar (b₁ + b₂ + b₃)) =
        (if b₁ = 0 then 0 else stdAddChar b₁) * (if b₂ = 0 then 0 else stdAddChar b₂) *
          (if b₃ = 0 then 0 else stdAddChar b₃) := by
      intro b₁ b₂ b₃
      by_cases h1 : b₁ = 0 <;> by_cases h2 : b₂ = 0 <;> by_cases h3 : b₃ = 0 <;>
        simp [h1, h2, h3, AddChar.map_add_eq_mul]
    simp_rw [this]
    have key : (∑ b₁ : ZMod p, ∑ b₂ : ZMod p, ∑ b₃ : ZMod p,
        (if b₁ = 0 then 0 else stdAddChar b₁) * (if b₂ = 0 then 0 else stdAddChar b₂) *
          (if b₃ = 0 then 0 else stdAddChar b₃)) =
        (∑ t : ZMod p, if t = 0 then 0 else stdAddChar t) *
          (∑ t : ZMod p, if t = 0 then 0 else stdAddChar t) *
            (∑ t : ZMod p, if t = 0 then 0 else stdAddChar t) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [key, h3, sum_units_stdAddChar]
    ring
  have hsplit : ∀ b₁ b₂ b₃ : ZMod p, (if b₁ * b₂ * b₃ = 0 then stdAddChar (b₁ + b₂ + b₃) else 0) =
      stdAddChar (b₁ + b₂ + b₃) -
        (if b₁ * b₂ * b₃ = 0 then 0 else stdAddChar (b₁ + b₂ + b₃)) := by
    intro b₁ b₂ b₃
    split_ifs <;> simp
  simp_rw [hsplit, Finset.sum_sub_distrib, hall, hunits]
  ring

/-- Maynard's Lemma 14.1 follows from Polymath8a's (6.12) and (6.11). -/
theorem maynardLemma141_of_prop611b (h : Polymath8aProp611b) : MaynardLemma141 := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := polymath8aProp611a
  refine ⟨max C C', fun p _ c₁ c₂ hc => ?_⟩
  have hsq : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  by_cases hc₂ : c₂ = 0
  · -- `Kl₃(0; p) = p⁻¹`, so the sum is `p⁻¹` times (6.11).
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
    have hrw : (∑ b : (ZMod p)ˣ, stdAddChar (c₁ * (b : ZMod p)) * maynardKl3 p b *
        starRingEnd ℂ (maynardKl3 p (c₂ * (b : ZMod p)))) =
        (p : ℂ)⁻¹ * ∑ b : (ZMod p)ˣ, normKl3 p b * stdAddChar (c₁ * (b : ZMod p)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hc₂, zero_mul, maynardKl3_zero, maynardKl3_eq_normKl3 b.ne_zero]
      simp only [map_inv₀, map_natCast]
      ring
    rw [hrw, norm_mul, norm_inv, Complex.norm_natCast]
    have hb := hC' p c₁
    have hC'0 : 0 ≤ C' := by
      have : 0 ≤ C' * Real.sqrt p := (norm_nonneg _).trans hb
      have hpos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
      exact nonneg_of_mul_nonneg_left this hpos
    calc (p : ℝ)⁻¹ * ‖∑ b : (ZMod p)ˣ, normKl3 p b * stdAddChar (c₁ * (b : ZMod p))‖
        ≤ 1 * (C' * Real.sqrt p) := by
          apply mul_le_mul (inv_le_one_of_one_le₀ hp1) hb (norm_nonneg _) zero_le_one
      _ ≤ max C C' * Real.sqrt p := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hsq
  · have hrw : (∑ b : (ZMod p)ˣ, stdAddChar (c₁ * (b : ZMod p)) * maynardKl3 p b *
        starRingEnd ℂ (maynardKl3 p (c₂ * (b : ZMod p)))) =
        ∑ b : (ZMod p)ˣ, normKl3 p b *
          starRingEnd ℂ (normKl3 p ((Units.mk0 c₂ hc₂ : ZMod p) * b)) *
            stdAddChar (c₁ * (b : ZMod p)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [maynardKl3_eq_normKl3 b.ne_zero,
        maynardKl3_eq_normKl3 (mul_ne_zero hc₂ b.ne_zero), Units.val_mk0]
      ring
    rw [hrw]
    have hne : Units.mk0 c₂ hc₂ ≠ 1 ∨ c₁ ≠ 0 := by
      rcases hc with h1 | h2
      · exact Or.inr h1
      · left
        intro h
        apply h2
        simpa using congrArg Units.val h
    calc _ ≤ C * Real.sqrt p := hC p (Units.mk0 c₂ hc₂) c₁ hne
      _ ≤ max C C' * Real.sqrt p := mul_le_mul_of_nonneg_right (le_max_left _ _) hsq

/-- Maynard's Lemma 14.1 follows from the Polymath8a inputs already stated. -/
theorem maynardLemma141_of_polymath8a (h : Polymath8aDeligneInputs) : MaynardLemma141 :=
  maynardLemma141_of_prop611b h.2.1

end Deligne
