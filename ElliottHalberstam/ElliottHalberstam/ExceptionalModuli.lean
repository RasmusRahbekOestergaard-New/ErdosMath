import ElliottHalberstam.SiegelTheorem
import ElliottHalberstam.Equivalence

/-!
# Stage 9 — Exceptional moduli for the prime-counting discrepancy

Everything here uses E, the maximum over every reduced residue. There is
no loss of level from partial summation. The threshold is chosen so that
the moduli below it cost at most 8x/(log x)^A in total.
-/

open Finset
open scoped Classical

namespace ElliottHalberstam

noncomputable def primeWindow (σ θ : ℝ) (x : ℕ) : Finset ℕ :=
  Ioc ⌊(x : ℝ) ^ σ⌋₊ ⌊(x : ℝ) ^ θ⌋₊

/-- Only use moduli above a level where Bombieri–Vinogradov is available. -/
def PrimeWindowBound (σ θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
    ∑ q ∈ primeWindow σ θ x, E x q ≤ C * x / Real.log x ^ A

theorem primeWindow_subset (σ θ : ℝ) (x : ℕ) :
    primeWindow σ θ x ⊆ Icc 1 ⌊(x : ℝ) ^ θ⌋₊ := by
  intro q hq
  simp only [primeWindow, mem_Ioc, mem_Icc] at hq ⊢
  omega

theorem ehLevel_iff_primeWindow {σ : ℝ} (hσ : σ < 1 / 2) (θ : ℝ) :
    EHLevel θ ↔ PrimeWindowBound σ θ := by
  constructor
  · intro h A hA
    obtain ⟨C, hC, hc⟩ := h A hA
    exact ⟨C, hC, fun x hx ↦ (sum_le_sum_of_subset_of_nonneg
      (primeWindow_subset σ θ x) (fun q _ _ ↦ E_nonneg x q)).trans (hc x hx)⟩
  · intro h A hA
    obtain ⟨C, hC, hc⟩ := h A hA
    obtain ⟨K, hK, hk⟩ := bombieriVinogradov σ hσ A hA
    refine ⟨K + C, by positivity, fun x hx ↦ ?_⟩
    let L := ⌊(x : ℝ) ^ σ⌋₊
    let U := ⌊(x : ℝ) ^ θ⌋₊
    have hd : Disjoint (Icc 1 L) (Ioc L U) := by
      rw [disjoint_left]
      exact fun q h₁ h₂ ↦ (not_lt.mpr (mem_Icc.mp h₁).2) (mem_Ioc.mp h₂).1
    have hs : Icc 1 U ⊆ Icc 1 L ∪ Ioc L U := by
      intro q hq
      simp only [mem_union, mem_Icc, mem_Ioc] at hq ⊢
      omega
    refine (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ ↦ E_nonneg x q)).trans ?_
    rw [sum_union hd, add_mul, add_div]
    exact add_le_add (hk x hx) (hc x hx)

/-- An exceptional modulus has at least one large discrepancy in the sense
of the maximum E. The inequality is strict. -/
noncomputable def exceptionalModuli (σ θ A : ℝ) (x : ℕ) : Finset ℕ :=
  (primeWindow σ θ x).filter fun q ↦
    (x : ℝ) / Real.log x ^ (A + 2) < (q.totient : ℝ) * E x q

noncomputable def exceptionalWeight (σ θ A : ℝ) (x : ℕ) : ℝ :=
  ∑ q ∈ exceptionalModuli σ θ A x, (q.totient : ℝ)⁻¹

theorem primeCut_le {θ : ℝ} (hθ : θ ≤ 1) {x : ℕ} (hx : 2 < x) :
    (⌊(x : ℝ) ^ θ⌋₊ : ℝ) ≤ x := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  exact (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg x) θ)).trans
    ((Real.rpow_le_rpow_of_exponent_le hx1 hθ).trans_eq (Real.rpow_one _))

theorem primeWindow_mem {σ θ : ℝ} (hθ : θ ≤ 1) {x : ℕ} (hx : 2 < x)
    {q : ℕ} (hq : q ∈ primeWindow σ θ x) : 1 ≤ q ∧ q ≤ x := by
  obtain ⟨h, h'⟩ := mem_Icc.mp (primeWindow_subset σ θ x hq)
  exact ⟨h, h'.trans (Nat.cast_le.mp (primeCut_le hθ hx))⟩

/-- Elementary upper bound on the full maximum. -/
theorem totient_mul_E_le_four {x q : ℕ} (hq : 1 ≤ q) (hqx : q ≤ x) :
    (q.totient : ℝ) * E x q ≤ 4 * x := by
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have ht : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have ht' : (q.totient : ℝ) ≤ x := by exact_mod_cast (Nat.totient_le q).trans hqx
  have hb : (q.totient : ℝ) * ((x : ℝ) / q) ≤ x :=
    (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (x : ℝ) / q)).trans_eq
      (mul_div_cancel₀ _ hq0.ne')
  have he : (q.totient : ℝ) * (2 * x * (q.totient : ℝ)⁻¹) = 2 * x := by field_simp
  have h := mul_le_mul_of_nonneg_left (E_le_trivial x hq) hp.le
  linarith only [ht', hb, he, h]

/-- Every nonexceptional modulus is accounted for, uniformly up to θ = 1. -/
theorem ordinaryModuli_saving {σ θ A : ℝ} (hθ : θ ≤ 1) {x : ℕ} (hx : 2 < x) :
    ∑ q ∈ primeWindow σ θ x \ exceptionalModuli σ θ A x, E x q ≤
      8 * x / Real.log x ^ A := by
  let S := primeWindow σ θ x \ exceptionalModuli σ θ A x
  have hx' : (2 : ℝ) < x := by exact_mod_cast hx
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hw : ∑ q ∈ S, (q.totient : ℝ)⁻¹ ≤ 8 * Real.log x ^ 2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity))
      (sum_inv_totient_le_sq hx' (primeCut_le hθ hx))
    exact fun q hq ↦ primeWindow_subset σ θ x (mem_sdiff.mp hq).1
  calc
    _ ≤ ∑ q ∈ S, (q.totient : ℝ)⁻¹ * (x / Real.log x ^ (A + 2)) := by
      refine sum_le_sum fun q hq ↦ ?_
      obtain ⟨h, hn⟩ := mem_sdiff.mp hq
      have hp : (0 : ℝ) < q.totient := by
        exact_mod_cast Nat.totient_pos.2 (primeWindow_mem hθ hx h).1
      rw [inv_mul_eq_div, le_div_iff₀ hp, mul_comm]
      exact le_of_not_gt fun ht ↦ hn (mem_filter.mpr ⟨h, ht⟩)
    _ ≤ 8 * Real.log x ^ 2 * (x / Real.log x ^ (A + 2)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by
      rw [Real.rpow_add hl, Real.rpow_two]
      field_simp

/-- The window estimate follows from control on the exceptional moduli only. -/
theorem primeWindow_of_exceptional {σ θ : ℝ} (hθ : θ ≤ 1)
    (h : ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
      ∑ q ∈ exceptionalModuli σ θ A x, E x q ≤ C * x / Real.log x ^ A) :
    PrimeWindowBound σ θ := by
  intro A hA
  obtain ⟨C, hC, hc⟩ := h A hA
  refine ⟨8 + C, by positivity, fun x hx ↦ ?_⟩
  have hs : exceptionalModuli σ θ A x ⊆ primeWindow σ θ x := filter_subset _ _
  rw [← sum_sdiff hs, add_mul, add_div]
  exact add_le_add (ordinaryModuli_saving hθ hx) (hc x hx)

/-- A necessary and sufficient concentration condition, measured across moduli. -/
def ExceptionalWeightBound (σ θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
    exceptionalWeight σ θ A x ≤ C / Real.log x ^ A

theorem ehLevel_iff_exceptionalWeight {σ θ : ℝ} (hσ : σ < 1 / 2) (hθ : θ ≤ 1) :
    EHLevel θ ↔ ExceptionalWeightBound σ θ := by
  rw [ehLevel_iff_primeWindow hσ]
  constructor
  · intro h A hA
    obtain ⟨C, hC, hc⟩ := h (A + (A + 2)) (by linarith)
    refine ⟨C, hC, fun x hx ↦ ?_⟩
    have hx' : (2 : ℝ) < x := by exact_mod_cast hx
    have hl : 0 < Real.log x := Real.log_pos (by linarith)
    have hx0 : (0 : ℝ) < x := by linarith
    have ht : 0 < (x : ℝ) / Real.log x ^ (A + 2) := by positivity
    apply le_of_mul_le_mul_right _ ht
    calc
      _ ≤ ∑ q ∈ exceptionalModuli σ θ A x, E x q := by
        rw [exceptionalWeight, sum_mul]
        refine sum_le_sum fun q hq ↦ ?_
        obtain ⟨hm, hb⟩ := mem_filter.mp hq
        have hp : (0 : ℝ) < q.totient := by
          exact_mod_cast Nat.totient_pos.2 (primeWindow_mem hθ hx hm).1
        rw [inv_mul_eq_div, div_le_iff₀ hp, mul_comm]
        exact hb.le
      _ ≤ ∑ q ∈ primeWindow σ θ x, E x q :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ ↦ E_nonneg x q
      _ ≤ _ := (hc x hx).trans_eq (by rw [Real.rpow_add hl A (A + 2)]; ring)
  · intro h
    apply primeWindow_of_exceptional hθ
    intro A hA
    obtain ⟨C, hC, hc⟩ := h A hA
    refine ⟨4 * C, by positivity, fun x hx ↦ ?_⟩
    calc
      _ ≤ ∑ q ∈ exceptionalModuli σ θ A x, (q.totient : ℝ)⁻¹ * (4 * x) := by
        refine sum_le_sum fun q hq ↦ ?_
        obtain ⟨h1, h2⟩ := primeWindow_mem hθ hx (mem_filter.mp hq).1
        have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 h1
        rw [inv_mul_eq_div, le_div_iff₀ hp, mul_comm]
        exact totient_mul_E_le_four h1 h2
      _ ≤ C / Real.log x ^ A * (4 * x) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hc x hx) (by positivity)
      _ = _ := by ring

end ElliottHalberstam
