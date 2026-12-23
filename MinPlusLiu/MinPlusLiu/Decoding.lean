/-
Lemma 2.2 (Reading a sum) and the halving argument (6) of Section 5.1.

* `digits_unique`: integral digits of bounded size are determined by `∑ tᵣ μᵣ` when each form
  dominates the weighted sum of the smaller ones.
* `digits_unique_of_separated`: the same under the paper's separation `μᵣ₊₁ > N μᵣ` with
  `2·B·b ≤ N` (the paper takes `N = n^200`, `B = n^50`, `b ≤ n`).
* `halving_bound`: (6), `|2ᵗFₜ − F₀| ≤ ∑_{ℓ=1}^t 2^ℓ Eℓ`.
-/
import Mathlib

namespace MinPlusLiu

open Finset

/-- Lemma 2.2: if `2B ∑_{s<r} μₛ < μᵣ` for every `r`, two digit vectors bounded by `B` with the
same grouped value coincide. -/
theorem digits_unique (b : ℕ) (μ : ℕ → ℝ) (B : ℝ)
    (hdom : ∀ r < b, 2 * B * ∑ s ∈ range r, μ s < μ r) (t t' : ℕ → ℤ)
    (ht : ∀ r < b, |(t r : ℝ)| ≤ B) (ht' : ∀ r < b, |(t' r : ℝ)| ≤ B)
    (he : ∑ r ∈ range b, (t r : ℝ) * μ r = ∑ r ∈ range b, (t' r : ℝ) * μ r) :
    ∀ r < b, t r = t' r := by
  induction b with
  | zero => intro r hr; omega
  | succ b ih =>
    -- the smaller forms are nonnegative
    have hμpos : ∀ r < b + 1, 0 < μ r := by
      intro r hr
      have := hdom r hr
      have hB : 0 ≤ B := le_trans (abs_nonneg _) (ht 0 (by omega))
      have hsum : 0 ≤ ∑ s ∈ range r, μ s := by
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [sum_range_succ]
          have h1 := ihr (by omega) (hdom r (by omega))
          have h2 := hdom r (by omega)
          nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB) h1]
      nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB) hsum]
    rw [sum_range_succ, sum_range_succ] at he
    -- the top digit
    have htop : t b = t' b := by
      have hdiff : ((t b : ℝ) - t' b) * μ b = ∑ r ∈ range b, ((t' r : ℝ) - t r) * μ r := by
        simp only [sub_mul, sum_sub_distrib]; linarith
      have hbound : |∑ r ∈ range b, ((t' r : ℝ) - t r) * μ r| ≤ 2 * B * ∑ r ∈ range b, μ r := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [mul_sum]
        refine sum_le_sum fun r hr => ?_
        have hr' : r < b := mem_range.1 hr
        rw [abs_mul, abs_of_pos (hμpos r (by omega))]
        refine mul_le_mul_of_nonneg_right ?_ (hμpos r (by omega)).le
        have := ht r (by omega); have := ht' r (by omega)
        calc |(t' r : ℝ) - t r| ≤ |(t' r : ℝ)| + |(t r : ℝ)| := abs_sub _ _
          _ ≤ 2 * B := by linarith
      have hlt : |((t b : ℝ) - t' b)| * μ b < μ b := by
        rw [← abs_of_pos (hμpos b (by omega)), ← abs_mul, hdiff, abs_of_pos (hμpos b (by omega))]
        exact lt_of_le_of_lt hbound (hdom b (by omega))
      have h1 : |((t b : ℝ) - t' b)| < 1 := by
        have := hμpos b (by omega)
        by_contra h; push Not at h; nlinarith
      have h2 : |t b - t' b| < 1 := by exact_mod_cast h1
      have := abs_lt.1 h2
      omega
    intro r hr
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
    · refine ih (fun r hr => hdom r (by omega)) (fun r hr => ht r (by omega))
        (fun r hr => ht' r (by omega)) ?_ r hr
      rw [htop] at he; linarith
    · exact htop

/-- Lemma 2.2 with the paper's separation: `0 < μ₀`, `N μᵣ < μᵣ₊₁`, digits bounded by `B` and
`2·B·b ≤ N`. «Call a list of positive real forms `µ₀ < · · · < µ_{b−1}` separated if
`µ_{r+1} > n^200 µ_r`.» -/
theorem digits_unique_of_separated (b : ℕ) (μ : ℕ → ℝ) (B N : ℝ) (hB : 0 ≤ B) (hN : 1 ≤ N)
    (hμ0 : 0 < μ 0) (hsep : ∀ r, r + 1 < b → N * μ r < μ (r + 1)) (hBN : 2 * B * b ≤ N)
    (t t' : ℕ → ℤ) (ht : ∀ r < b, |(t r : ℝ)| ≤ B) (ht' : ∀ r < b, |(t' r : ℝ)| ≤ B)
    (he : ∑ r ∈ range b, (t r : ℝ) * μ r = ∑ r ∈ range b, (t' r : ℝ) * μ r) :
    ∀ r < b, t r = t' r := by
  refine digits_unique b μ B ?_ t t' ht ht' he
  -- every smaller form is at most `μᵣ / N`, so `∑_{s<r} μₛ ≤ r μᵣ / N`
  have hpos : ∀ r < b, 0 < μ r := by
    intro r hr
    induction r with
    | zero => exact hμ0
    | succ r ihr =>
      have := ihr (by omega); have := hsep r hr
      nlinarith
  have hsmall : ∀ r < b, ∀ s < r, N * μ s ≤ μ r := by
    intro r hr s hs
    induction r with
    | zero => omega
    | succ r ihr =>
      have h1 := hsep r hr
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
      · have h2 := ihr (by omega) hs
        have h3 := hpos r (by omega)
        nlinarith
      · exact h1.le
  intro r hr
  have hsum : N * ∑ s ∈ range r, μ s ≤ r * μ r := by
    rw [mul_sum]
    calc ∑ s ∈ range r, N * μ s ≤ ∑ _s ∈ range r, μ r :=
          sum_le_sum fun s hs => hsmall r hr s (mem_range.1 hs)
      _ = r * μ r := by simp
  have hμr := hpos r hr
  have hrb : (r : ℝ) < b := by exact_mod_cast hr
  have hS : 0 ≤ ∑ s ∈ range r, μ s :=
    sum_nonneg fun s hs => (hpos s (by have := mem_range.1 hs; omega)).le
  -- `2B ∑ < μᵣ`: multiply through by `N ≥ 1`
  rcases hB.lt_or_eq with hBpos | hB0
  · have hrb' : (r : ℝ) + 1 ≤ b := by exact_mod_cast hr
    have key : N * (2 * B * ∑ s ∈ range r, μ s) < N * μ r := by
      calc N * (2 * B * ∑ s ∈ range r, μ s) = 2 * B * (N * ∑ s ∈ range r, μ s) := by ring
        _ ≤ 2 * B * (r * μ r) := mul_le_mul_of_nonneg_left hsum (by linarith)
        _ = (2 * B * r) * μ r := by ring
        _ < N * μ r := by
            refine mul_lt_mul_of_pos_right ?_ hμr
            nlinarith
    exact lt_of_mul_lt_mul_left key (by linarith)
  · rw [← hB0]; simpa using hμr

/-- (6), with one error bound per layer: if `|Fℓ − Fℓ₋₁/2| ≤ Eℓ` for `1 ≤ ℓ ≤ t`, then
`|2ᵗFₜ − F₀| ≤ ∑_{ℓ=1}^t 2^ℓ Eℓ`. «Hence the identity follows by telescoping.» -/
theorem halving_bound (F E : ℕ → ℝ) (t : ℕ)
    (h : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ t → |F ℓ - F (ℓ - 1) / 2| ≤ E ℓ) :
    |2 ^ t * F t - F 0| ≤ ∑ ℓ ∈ Finset.Icc 1 t, 2 ^ ℓ * E ℓ := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ih' := ih fun ℓ h1 h2 => h ℓ h1 (by omega)
    have hl := h (t + 1) (by omega) le_rfl
    simp only [Nat.add_sub_cancel] at hl
    rw [Finset.sum_Icc_succ_top (by omega)]
    have : 2 ^ (t + 1) * F (t + 1) - F 0 =
        (2 ^ t * F t - F 0) + 2 ^ (t + 1) * (F (t + 1) - F t / 2) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ih' ?_)
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left hl (by positivity)

/-- (6) with the sum over groups at each layer: if the error of every group at layer `ℓ` is
bounded by `e ℓ g`, the per-layer bound is the sum over the groups. -/
theorem halving_bound_groups {γ : Type*} (F : ℕ → ℝ) (t : ℕ) (groups : ℕ → Finset γ)
    (e : ℕ → γ → ℝ) (dev : ℕ → γ → ℝ)
    (hdev : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ t → F ℓ - F (ℓ - 1) / 2 = ∑ g ∈ groups ℓ, dev ℓ g)
    (he : ∀ ℓ g, |dev ℓ g| ≤ e ℓ g) :
    |2 ^ t * F t - F 0| ≤ ∑ ℓ ∈ Finset.Icc 1 t, 2 ^ ℓ * ∑ g ∈ groups ℓ, e ℓ g := by
  refine halving_bound F (fun ℓ => ∑ g ∈ groups ℓ, e ℓ g) t fun ℓ h1 h2 => ?_
  rw [hdev ℓ h1 h2]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => he ℓ g)

end MinPlusLiu
