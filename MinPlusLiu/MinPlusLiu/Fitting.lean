/-
Lemma 7.2 (Fitting alternative): the exact steps of the weighted fit.

Large residual.
* `lsq_orthogonal`: for a least-squares solution `z` of `U z ≈ u` with residual `r = u − U z`:
  `Uᵀ r = 0`, `‖r‖² = rᵀu`, and when `V J = U E'` and `u = V y`, the vector `h = Vᵀ r` satisfies
  `hᵀ J ξ = 0` for every `ξ` and `hᵀ y = ‖r‖²` (Lemma 7.2, "Orthogonality and the restriction to
  prefixes imply `hᵀJ = 0`, `hᵀy = ‖r‖²`").
* `floor_multiplier_close`: the rounded cut-row multiplier `⌊Z_a (Vᵀr̃)_f⌋` is within `2` of
  `Z_a h_f` ("Each multiplier differs from `Z_a h_f` by at most two").
* `cut_form_window`: from `|W_a ξ − Z_a H_a| ≤ 2n³a`, `Z_a |H_a| ≥ n²⁹⁰a/2`, `|W_a ξ| ≤ n¹⁵²¹a`
  and a cut `a' > n²²⁰⁰ a`, the new form satisfies `n²⁰⁰ a < |W_a ξ| < a'/n²⁰⁰`.
* `insert_at_cut`: inserting such a form into the survey lengthens the longest separated sequence
  ("Since the cut has no intervening survey value, the length of a longest separated sequence
  increases").

Small residual.
* `round_row_error`: rounding coordinates to the nearest integer changes `f ξ` by at most half the
  absolute coefficient sum, so at most two for rows of absolute sum four.
* `prod_rel_error`: `k` factors each approximated from below with relative error `δ` give relative
  error at most `kδ` ("Fewer than `n⁴` steps give relative error at most `n^{−1590}`").
* `denominator_bounds`: `S(w_f)/2 ≤ D_f ≤ 4 S(w_f)` for the power-of-two denominator of a group.
-/
import Mathlib

namespace MinPlusLiu

open Finset Matrix

/-! ### Large residual -/

section LSQ

variable {ι κ ρ σ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype σ]

/-- Lemma 7.2, large residual. `z` solves the normal equations `(Uz)ᵀU = uᵀU`, `r = u − Uz`,
`V J = U E'` (the paper's `V J = (0, U E)`), `u = V y` and `h = Vᵀ r`. Then `Uᵀ r = 0`,
`‖r‖² = r ⬝ u`, `h ⬝ (J ξ) = 0` for all `ξ` (in particular `∑ h_f d_f = 0`), and `h ⬝ y = ‖r‖²`. -/
theorem lsq_orthogonal (U : Matrix ι κ ℝ) (u : ι → ℝ) (z : κ → ℝ)
    (hnormal : (U *ᵥ z) ᵥ* U = u ᵥ* U) (V : Matrix ι ρ ℝ) (J : Matrix ρ σ ℝ) (E' : Matrix κ σ ℝ)
    (hVJ : V * J = U * E') (y : ρ → ℝ) (hu : u = V *ᵥ y) :
    let r := u - U *ᵥ z
    let h := r ᵥ* V
    r ᵥ* U = 0 ∧ r ⬝ᵥ r = r ⬝ᵥ u ∧ (∀ ξ : σ → ℝ, h ⬝ᵥ (J *ᵥ ξ) = 0) ∧ h ⬝ᵥ y = r ⬝ᵥ r := by
  intro r h
  have hrU : r ᵥ* U = 0 := by
    simp only [r, sub_vecMul, hnormal, sub_self]
  have hrr : r ⬝ᵥ r = r ⬝ᵥ u := by
    have : r ⬝ᵥ (U *ᵥ z) = 0 := by rw [dotProduct_mulVec, hrU, zero_dotProduct]
    calc r ⬝ᵥ r = r ⬝ᵥ u - r ⬝ᵥ (U *ᵥ z) := by simp only [r, dotProduct_sub]
      _ = r ⬝ᵥ u := by rw [this, sub_zero]
  refine ⟨hrU, hrr, ?_, ?_⟩
  · intro ξ
    calc h ⬝ᵥ (J *ᵥ ξ) = r ⬝ᵥ (V *ᵥ (J *ᵥ ξ)) := by rw [dotProduct_mulVec r V]
      _ = r ⬝ᵥ ((U * E') *ᵥ ξ) := by rw [mulVec_mulVec, hVJ]
      _ = (r ᵥ* U) ⬝ᵥ (E' *ᵥ ξ) := by rw [← mulVec_mulVec, dotProduct_mulVec]
      _ = 0 := by rw [hrU, zero_dotProduct]
  · calc h ⬝ᵥ y = r ⬝ᵥ (V *ᵥ y) := by rw [dotProduct_mulVec r V]
      _ = r ⬝ᵥ r := by rw [← hu, hrr]

end LSQ

/-- Lemma 7.2: if the computed coefficient `x` is within `δ` of `h_f` and `Z δ ≤ 1`, the rounded
multiplier `⌊Z x⌋` differs from `Z h_f` by at most two. -/
theorem floor_multiplier_close (Z x hf δ : ℝ) (hZ : 0 ≤ Z) (hx : |x - hf| ≤ δ) (hZδ : Z * δ ≤ 1) :
    |(⌊Z * x⌋ : ℝ) - Z * hf| ≤ 2 := by
  have h1 := Int.floor_le (Z * x)
  have h2 := Int.lt_floor_add_one (Z * x)
  have h3 : |Z * x - Z * hf| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hZ]
    calc Z * |x - hf| ≤ Z * δ := mul_le_mul_of_nonneg_left hx hZ
      _ ≤ 1 := hZδ
  rw [abs_le] at h3 ⊢
  constructor <;> linarith [h3.1, h3.2]

/-- Lemma 7.2, the useful cut: with `n ≥ 2`, `a > 0`, a cut `a' > n²²⁰⁰ a`,
`|W − Z H| ≤ 2n³a`, `|Z H| ≥ n²⁹⁰ a / 2` and `|W| ≤ n¹⁵²¹ a`, the form `W` satisfies
`n²⁰⁰ a < |W| < a' / n²⁰⁰`. -/
theorem cut_form_window (n a a' W ZH : ℝ) (hn : 2 ≤ n) (ha : 0 < a) (hcut : n ^ 2200 * a < a')
    (hclose : |W - ZH| ≤ 2 * n ^ 3 * a) (hlarge : n ^ 290 * a / 2 ≤ |ZH|)
    (hW : |W| ≤ n ^ 1521 * a) :
    n ^ 200 * a < |W| ∧ |W| < a' / n ^ 200 := by
  have hn1 : 1 ≤ n := by linarith
  have hp200 : 0 < n ^ 200 := by positivity
  constructor
  · have h3 : n ^ 3 ≤ n ^ 200 := pow_le_pow_right₀ hn1 (by norm_num)
    have h90 : (2 : ℝ) ^ 90 ≤ n ^ 90 := pow_le_pow_left₀ (by norm_num) hn 90
    have hsplit : n ^ 290 = n ^ 90 * n ^ 200 := by rw [← pow_add]
    have htri : |ZH| - |W - ZH| ≤ |W| := by
      have := abs_sub_abs_le_abs_sub ZH W
      rw [abs_sub_comm] at this; linarith [abs_sub_comm W ZH]
    have hbig : n ^ 200 * a + 2 * n ^ 3 * a < n ^ 290 * a / 2 := by
      rw [hsplit]
      have h2 : (2 : ℝ) ^ 90 = 2 ^ 90 := rfl
      have hk : (8 : ℝ) ≤ 2 ^ 90 := by norm_num
      have : 8 * n ^ 200 ≤ n ^ 90 * n ^ 200 := by nlinarith
      nlinarith
    linarith
  · rw [lt_div_iff₀ hp200]
    have hlt : n ^ 1521 * n ^ 200 < n ^ 2200 := by
      rw [← pow_add]; exact pow_lt_pow_right₀ (by linarith) (by norm_num)
    calc |W| * n ^ 200 ≤ n ^ 1521 * a * n ^ 200 := mul_le_mul_of_nonneg_right hW hp200.le
      _ = n ^ 1521 * n ^ 200 * a := by ring
      _ < n ^ 2200 * a := mul_lt_mul_of_pos_right hlt ha
      _ < a' := hcut

/-- Lemma 7.2: a separated sequence `c` (`N c_r < c_{r+1}`, `N ≥ 0`) of survey values, none strictly
between `a` and `a'`, extends by a new value `v` with `N a < v` and `N v < a'` to a separated
sequence one longer. -/
theorem insert_at_cut (N a a' v : ℝ) (hN : 0 ≤ N) (hv1 : N * a < v) (hv2 : N * v < a')
    (c : List ℝ) (hc : c.IsChain (fun x y => N * x < y)) (hgap : ∀ x ∈ c, x ≤ a ∨ a' ≤ x) :
    ∃ c' : List ℝ, c'.length = c.length + 1 ∧ c'.IsChain (fun x y => N * x < y) ∧
      ∀ x ∈ c', x ∈ c ∨ x = v := by
  set p : ℝ → Bool := fun x => decide (x ≤ a)
  set c₁ := c.takeWhile p
  set c₂ := c.dropWhile p
  have hsplit : c₁ ++ c₂ = c := List.takeWhile_append_dropWhile
  have hc' := hc
  rw [← hsplit, List.isChain_append] at hc'
  obtain ⟨h₁, h₂, -⟩ := hc'
  refine ⟨c₁ ++ v :: c₂, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_cons, ← hsplit, List.length_append]; ring
  · rw [List.isChain_append]
    refine ⟨h₁, ?_, ?_⟩
    · -- `v` before the part at or above `a'`
      rcases hc2 : c₂ with _ | ⟨y, ys⟩
      · exact List.isChain_singleton v
      · rw [hc2] at h₂
        refine List.IsChain.cons_cons ?_ h₂
        have hy : y ∈ c := by rw [← hsplit, hc2]; simp
        have hnot : p y = false := by
          have := List.head_dropWhile_not p (l := c) (by rw [show c.dropWhile p = c₂ from rfl, hc2]; simp)
          simpa [show c.dropWhile p = c₂ from rfl, hc2] using this
        have hya : ¬ y ≤ a := by simpa [p] using hnot
        rcases hgap y hy with h | h
        · exact absurd h hya
        · linarith
    · intro x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      have hxmem : x ∈ c₁ := List.mem_of_getLast? hx
      have hxa : x ≤ a := by simpa [p] using List.mem_takeWhile_imp hxmem
      nlinarith
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · left; rw [← hsplit]; exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with h | h
      · right; exact h
      · left; rw [← hsplit]; exact List.mem_append_right _ h

/-! ### Small residual -/

/-- Lemma 7.2: rounding each coordinate to the nearest integer changes `∑ f_i ξ_i` by at most half
the absolute coefficient sum ("Rounding each coordinate to the nearest integer adds at most two per
equation", rows having absolute coefficient sum at most four). -/
theorem round_row_error {ι : Type*} (s : Finset ι) (f ξ : ι → ℝ) :
    |∑ i ∈ s, f i * (round (ξ i) : ℝ) - ∑ i ∈ s, f i * ξ i| ≤ (∑ i ∈ s, |f i|) / 2 := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ i ∈ s, (f i * (round (ξ i) : ℝ) - f i * ξ i)|
      ≤ ∑ i ∈ s, |f i * (round (ξ i) : ℝ) - f i * ξ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |f i| / 2 := by
        apply Finset.sum_le_sum; intro i _
        rw [← mul_sub, abs_mul]
        have := abs_sub_round (ξ i)
        rw [abs_sub_comm] at this
        calc |f i| * |(round (ξ i) : ℝ) - ξ i| ≤ |f i| * (1 / 2) :=
              mul_le_mul_of_nonneg_left this (abs_nonneg _)
          _ = |f i| / 2 := by ring
    _ = (∑ i ∈ s, |f i|) / 2 := by rw [Finset.sum_div]

/-- Lemma 7.2, numerical targets: if each of `k` positive factors is approximated from below with
relative error at most `δ ∈ [0, 1]`, the product has relative error at most `kδ`. -/
theorem prod_rel_error (k : ℕ) (s t : ℕ → ℝ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hs : ∀ i < k, 0 < s i) (hlow : ∀ i < k, (1 - δ) * s i ≤ t i) (hup : ∀ i < k, t i ≤ s i) :
    (1 - k * δ) * ∏ i ∈ range k, s i ≤ ∏ i ∈ range k, t i ∧
      ∏ i ∈ range k, t i ≤ ∏ i ∈ range k, s i := by
  have hpos : 0 ≤ ∏ i ∈ range k, s i :=
    Finset.prod_nonneg (fun i hi => (hs i (Finset.mem_range.mp hi)).le)
  have ht0 : ∀ i ∈ range k, 0 ≤ (1 - δ) * s i := fun i hi =>
    mul_nonneg (by linarith) (hs i (Finset.mem_range.mp hi)).le
  constructor
  · have h1 : ∏ i ∈ range k, (1 - δ) * s i ≤ ∏ i ∈ range k, t i :=
      Finset.prod_le_prod ht0 (fun i hi => hlow i (Finset.mem_range.mp hi))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at h1
    have hb : 1 - k * δ ≤ (1 - δ) ^ k := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -δ by linarith) k
      simpa [sub_eq_add_neg, mul_neg] using this
    calc (1 - k * δ) * ∏ i ∈ range k, s i ≤ (1 - δ) ^ k * ∏ i ∈ range k, s i :=
          mul_le_mul_of_nonneg_right hb hpos
      _ ≤ ∏ i ∈ range k, t i := h1
  · exact Finset.prod_le_prod
      (fun i hi => le_trans (ht0 i hi) (hlow i (Finset.mem_range.mp hi)))
      (fun i hi => hup i (Finset.mem_range.mp hi))

/-- Lemma 7.2, "For the group of a row `f` the denominator `D_f` satisfies
`S(w_f)/2 ≤ D_f ≤ 4S(w_f)`": `S` nondecreasing with `S(t)/t` nonincreasing, the row weight `w`
and the group end `v` satisfy `w ≤ v < 2w`, the approximation `Ŝ` of `S(v)` is within a factor two
from below, and `D` is a power of two with `Ŝ ≤ D ≤ 2Ŝ`. -/
theorem denominator_bounds (S : ℝ → ℝ) (hS : ∀ s t, 0 < s → s ≤ t → S s ≤ S t)
    (hc : ∀ s t, 0 < s → s ≤ t → S t / t ≤ S s / s) (w v Shat D : ℝ) (hw : 0 < w) (hwv : w ≤ v)
    (hv2 : v < 2 * w) (hShat1 : S v / 2 ≤ Shat) (hShat2 : Shat ≤ S v) (hD1 : Shat ≤ D)
    (hD2 : D ≤ 2 * Shat) : S w / 2 ≤ D ∧ D ≤ 4 * S w := by
  have h1 := hS w v hw hwv
  have hv : 0 < v := lt_of_lt_of_le hw hwv
  have h2 : S v ≤ 2 * S w := by
    have hcv := hc w v hw hwv
    rw [div_le_div_iff₀ hv hw] at hcv
    -- `S v · w ≤ S w · v < S w · 2w`
    by_cases hSw : S w ≤ 0
    · nlinarith
    · push Not at hSw
      nlinarith
  constructor <;> linarith

end MinPlusLiu
