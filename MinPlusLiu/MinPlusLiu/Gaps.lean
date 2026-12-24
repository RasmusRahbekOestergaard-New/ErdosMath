/-
Sections 6, 7.1 and 8: gaps, scales, roots and steps.

* `gap_split`: in a sorted list split at a largest adjacent gap `w`, a pair separated by the split
  has distance between `w` and `L · w`, `L` the number of gaps (§6, "an opposite-side pair
  separated here has distance in `[w, 2nw]`").
* `exists_dyadic_scale`: a value `u ∈ [b, 2ᴶ b]` lies in some `[2ʲ b, 2ʲ⁺¹ b)` with `j < J`, or
  equals `2ᴶ b` (§6, the scales `2ʲ b` cover with successive ratios two).
* `card_roots_le`: disjoint sets of at least `L₀` vertices among `n` number at most `n / L₀`
  (Lemma 7.1, "each new root consumes at least `L₀` previously inactive vertices").
* `other_step_bound`: for `S` increasing with `S(w)/w` decreasing, a step `d' ≤ K d` has
  `c(max(G, d')) d' ≤ K c(max(G, d)) d` and `S(max(G, d')) ≤ K S(max(G, d))` (Lemma 8.1).
-/
import Mathlib

namespace MinPlusLiu

open Finset

/-- Section 6: let `x₀ ≤ x₁ ≤ ⋯ ≤ x_L` and let the gap after position `s < L` be a largest adjacent
gap `w`. A pair `i ≤ s < j` has `w ≤ x_j − x_i ≤ L · w`. -/
theorem gap_split (x : ℕ → ℝ) (L s : ℕ) (hs : s < L) (hmono : ∀ i < L, x i ≤ x (i + 1))
    (hmax : ∀ i < L, x (i + 1) - x i ≤ x (s + 1) - x s) (i j : ℕ) (hi : i ≤ s) (hj : s < j)
    (hjL : j ≤ L) :
    x (s + 1) - x s ≤ x j - x i ∧ x j - x i ≤ L * (x (s + 1) - x s) := by
  set w := x (s + 1) - x s
  -- monotone along the list
  have hmon : ∀ a b, a ≤ b → b ≤ L → x a ≤ x b := by
    intro a b hab hb
    induction b with
    | zero => have : a = 0 := by omega
              rw [this]
    | succ b ih =>
      rcases Nat.lt_or_ge a (b + 1) with h | h
      · exact (ih (by omega) (by omega)).trans (hmono b (by omega))
      · have : a = b + 1 := by omega
        rw [this]
  -- telescoping bound on a run of gaps
  have htel : ∀ a k, a + k ≤ L → x (a + k) - x a ≤ k * w := by
    intro a k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := hmax (a + k) (by omega)
      rw [show a + (k + 1) = a + k + 1 by ring]
      push_cast
      linarith
  constructor
  · have h1 := hmon i s hi (by omega)
    have h2 := hmon (s + 1) j hj (by omega)
    linarith
  · have h := htel i (j - i) (by omega)
    rw [show i + (j - i) = j by omega] at h
    have hw : 0 ≤ w := by linarith [hmono s hs]
    have : ((j - i : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : j - i ≤ L)
    nlinarith

/-- Section 6: the dyadic scales `2ʲ b` cover `[b, 2ᴶ b]` with successive ratios two. -/
theorem exists_dyadic_scale (b u : ℝ) (hb : 0 < b) (J : ℕ) (hu1 : b ≤ u) (hu2 : u ≤ 2 ^ J * b) :
    u = 2 ^ J * b ∨ ∃ j < J, 2 ^ j * b ≤ u ∧ u < 2 ^ (j + 1) * b := by
  induction J with
  | zero => left; simp at hu2 ⊢; linarith
  | succ J ih =>
    by_cases h : u ≤ 2 ^ J * b
    · rcases ih h with h' | ⟨j, hj, h1, h2⟩
      · right; exact ⟨J, by omega, by linarith, by rw [pow_succ]; nlinarith⟩
      · right; exact ⟨j, by omega, h1, h2⟩
    · push Not at h
      rcases lt_or_eq_of_le hu2 with h2 | h2
      · right; exact ⟨J, by omega, h.le, h2⟩
      · left; exact h2

/-- Lemma 7.1: pairwise disjoint sets of at least `L₀ > 0` elements inside a set of size `n` number
at most `n / L₀`. -/
theorem card_roots_le {α ι : Type*} [DecidableEq α] (V : Finset α) (R : Finset ι) (A : ι → Finset α)
    (hsub : ∀ i ∈ R, A i ⊆ V) (hdisj : Set.PairwiseDisjoint (R : Set ι) A) (L₀ : ℕ) (hL : 0 < L₀)
    (hsize : ∀ i ∈ R, L₀ ≤ (A i).card) : R.card ≤ V.card / L₀ := by
  rw [Nat.le_div_iff_mul_le hL]
  calc R.card * L₀ = ∑ _i ∈ R, L₀ := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ R, (A i).card := Finset.sum_le_sum hsize
    _ = (R.biUnion A).card := (Finset.card_biUnion hdisj).symm
    _ ≤ V.card := Finset.card_le_card (Finset.biUnion_subset.mpr hsub)

/-- Lemma 8.1, "every other improvement has steps `d' ≤ 2nd`, so `c(max(G, d'))d' ≤ 2n b*` and
`S(max(G, d')) ≤ 2n S(w)`": for a scale `S` that increases with `S(t)/t` nonincreasing on positive
reals, `K ≥ 1`, `0 < d' ≤ K d` and `G > 0`. -/
theorem other_step_bound (S : ℝ → ℝ) (hS : ∀ s t, 0 < s → s ≤ t → S s ≤ S t)
    (hc : ∀ s t, 0 < s → s ≤ t → S t / t ≤ S s / s) (hSpos : ∀ t, 0 < t → 0 < S t)
    (G d d' K : ℝ) (hG : 0 < G) (hd : 0 < d) (hd' : 0 < d') (hK : 1 ≤ K) (hdd : d' ≤ K * d) :
    S (max G d') / max G d' * d' ≤ K * (S (max G d) / max G d * d) ∧
      S (max G d') ≤ K * S (max G d) := by
  set w := max G d
  set w' := max G d'
  have hw : 0 < w := lt_max_of_lt_left hG
  have hw' : 0 < w' := lt_max_of_lt_left hG
  have hdw : d ≤ w := le_max_right _ _
  have hdw' : d' ≤ w' := le_max_right _ _
  have hSw := hSpos w hw
  have hSw' := hSpos w' hw'
  -- `w' ≤ K w`
  have hww : w' ≤ K * w := by
    apply max_le
    · nlinarith [le_max_left G d]
    · nlinarith
  rcases le_or_gt w w' with h | h
  · -- `c(w') ≤ c(w)`
    have hcw := hc w w' hw h
    have hc0 : 0 ≤ S w / w := div_nonneg hSw.le hw.le
    constructor
    · calc S w' / w' * d' ≤ S w / w * d' := mul_le_mul_of_nonneg_right hcw hd'.le
        _ ≤ S w / w * (K * d) := mul_le_mul_of_nonneg_left hdd hc0
        _ = K * (S w / w * d) := by ring
    · have : S w' ≤ S w / w * w' := by
        have := mul_le_mul_of_nonneg_right hcw hw'.le
        rwa [div_mul_cancel₀ _ hw'.ne'] at this
      calc S w' ≤ S w / w * w' := this
        _ ≤ S w / w * (K * w) := mul_le_mul_of_nonneg_left hww hc0
        _ = K * S w := by field_simp
  · -- `w' < w`: then `w = d` and `S(w') ≤ S(w)`
    have hSS := hS w' w hw' h.le
    have hwd : w = d := by
      rcases le_total G d with hGd | hGd
      · exact max_eq_right hGd
      · have h1 : w = G := max_eq_left hGd
        have h2 : G ≤ w' := le_max_left _ _
        linarith
    have h1 : S w' / w' * d' ≤ S w' := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hw']
      exact mul_le_mul_of_nonneg_left hdw' hSw'.le
    have h2 : S w / w * d = S w := by rw [hwd]; field_simp
    constructor
    · rw [h2]; nlinarith
    · nlinarith

end MinPlusLiu
