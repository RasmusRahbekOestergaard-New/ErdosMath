import Erdos128.Grotzsch

/-!
# Erdős Problem 128: Lemma E (a heavy independent set gives a good half)

## Results

* `edgeW_le_sq_div_four` (**weighted Mantel**): on a triangle-free graph, for weights `x ≥ 0`,
  `e(x) ≤ (∑ x)² / 4`.
* `exists_half_le_of_indep_bound`: if `I` is an independent set with `x(I) = 1/2 - t`, `t ≥ 0`,
  the half that takes all of `I` and the fraction `t / x(R)` of every other vertex has edge weight
  at most `t·(1/2 - t) + t²/4 = t/2 - 3t²/4`.
* `exists_half_le_of_indep` (**Lemma E**): if `x(I) ≥ 1/2 - 427/10000` for an independent set
  `I`, some half has edge weight at most `1/50`.
* `grotzsch_lemmaE`: the same for the Grötzsch graph, so the certificate search only has to cover
  `P_δ = {x : x(I) ≤ 1/2 - δ for every independent I}` with `δ = 427/10000`.

## Proof of weighted Mantel

Write `d v = ∑_{u ~ v} x u` and `E = ∑_v x v · d v = 2·e(x)`, `S = ∑ x`. For an edge `uv` the
neighbourhoods of `u` and `v` are disjoint, so `d u + d v ≤ S`, and symmetrising gives
`∑_v x v · (d v)² ≤ S·E/2`. Expanding `∑_v x v · (S·d v - E)² ≥ 0` gives
`E² ≤ S·∑_v x v · (d v)² ≤ S²·E/2`, hence `E ≤ S²/2`.
-/

namespace Erdos128.Slab

open Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Weighted degree `d v = ∑_{u ~ v} x u`. -/
def wdeg (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (v : V) : ℝ :=
  ∑ u, if G.Adj v u then x u else 0

/-- The cross term `∑_{(u,v) : u ~ v} p u · q v` over ordered pairs. -/
def cross (G : SimpleGraph V) [DecidableRel G.Adj] (p q : V → ℝ) : ℝ :=
  ∑ u, ∑ v, if G.Adj u v then p u * q v else 0

theorem cross_comm (p q : V → ℝ) : cross G q p = cross G p q := by
  unfold cross
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have hc : G.Adj v u ↔ G.Adj u v := G.adj_comm v u
  by_cases h : G.Adj u v <;> simp [h, hc, mul_comm]

theorem cross_self (x : V → ℝ) : cross G x x = ∑ v, x v * wdeg G x v := by
  unfold cross wdeg
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

theorem edgeW_eq_cross (x : V → ℝ) : edgeW G x = cross G x x / 2 := rfl

theorem edgeW_add (p q : V → ℝ) :
    edgeW G (p + q) = edgeW G p + edgeW G q + cross G p q := by
  have h : cross G (p + q) (p + q) = cross G p p + cross G q q + cross G p q + cross G q p := by
    unfold cross
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp only [Pi.add_apply]
    split_ifs <;> ring
  rw [edgeW_eq_cross, edgeW_eq_cross, edgeW_eq_cross, h, cross_comm p q]
  ring

theorem edgeW_smul (μ : ℝ) (x : V → ℝ) : edgeW G (fun v => μ * x v) = μ ^ 2 * edgeW G x := by
  rw [edgeW_eq_cross, edgeW_eq_cross]
  unfold cross
  rw [mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

/-- A weighting supported on an independent set has no edge weight. -/
theorem edgeW_eq_zero_of_indep (I : Finset V) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (p : V → ℝ) (hp : ∀ v, v ∉ I → p v = 0) : edgeW G p = 0 := by
  rw [edgeW_eq_cross]
  unfold cross
  rw [div_eq_zero_iff]; left
  refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
  split_ifs with h
  · by_cases hu : u ∈ I
    · by_cases hv : v ∈ I
      · exact absurd h (hI u hu v hv)
      · simp [hp v hv]
    · simp [hp u hu]
  · rfl

theorem cross_le (p q : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v) :
    cross G p q ≤ (∑ v, p v) * ∑ v, q v := by
  unfold cross
  rw [sum_mul]
  refine sum_le_sum fun u _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (hp u) (hq v)

/-- In a triangle-free graph, the two ends of an edge have weighted degrees summing to at most
the total weight. -/
theorem wdeg_add_le (hG : G.CliqueFree 3) {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) {u v : V}
    (huv : G.Adj u v) : wdeg G x u + wdeg G x v ≤ ∑ w, x w := by
  unfold wdeg
  rw [← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  by_cases hu : G.Adj u w <;> by_cases hv : G.Adj v w
  · classical exact (not_triangle hG huv hu hv).elim
  all_goals simp [hu, hv, hx0 w]

/-- **Weighted Mantel.** On a triangle-free graph, `e(x) ≤ (∑ x)² / 4` for weights `x ≥ 0`. -/
theorem edgeW_le_sq_div_four (hG : G.CliqueFree 3) (x : V → ℝ) (hx0 : ∀ v, 0 ≤ x v) :
    edgeW G x ≤ (∑ v, x v) ^ 2 / 4 := by
  set S := ∑ v, x v with hS
  set d := wdeg G x with hd
  set E := ∑ v, x v * d v with hE
  have hEc : cross G x x = E := cross_self x
  have hd0 : ∀ v, 0 ≤ d v := fun v => sum_nonneg fun u _ => by split_ifs <;> simp [hx0 u]
  have hE0 : 0 ≤ E := sum_nonneg fun v _ => mul_nonneg (hx0 v) (hd0 v)
  have hS0 : 0 ≤ S := sum_nonneg fun v _ => hx0 v
  -- `∑ x d² ≤ S E / 2`
  have hQ1 : ∑ v, x v * d v ^ 2 = cross G (fun v => x v * d v) x := by
    unfold cross
    refine sum_congr rfl fun v _ => ?_
    have hdv : d v = ∑ u, if G.Adj v u then x u else 0 := rfl
    rw [sq, ← mul_assoc]
    nth_rewrite 2 [hdv]
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  have hQ1' : ∑ v, x v * d v ^ 2 = cross G x (fun v => x v * d v) :=
    hQ1.trans (cross_comm x _)
  have hQ : 2 * ∑ v, x v * d v ^ 2 ≤ S * E := by
    have h2 : 2 * ∑ v, x v * d v ^ 2 =
        ∑ u, ∑ v, if G.Adj u v then x u * x v * (d u + d v) else 0 := by
      rw [two_mul]
      nth_rewrite 1 [hQ1]
      rw [hQ1']
      unfold cross
      rw [← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    rw [h2, ← hEc]
    unfold cross
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    split_ifs with h
    · have := wdeg_add_le hG hx0 h
      have hxx := mul_nonneg (hx0 u) (hx0 v)
      nlinarith
    · simp
  -- `E² ≤ S ∑ x d²`
  have hCS : 0 ≤ S * (S * ∑ v, x v * d v ^ 2 - E ^ 2) := by
    have h0 : 0 ≤ ∑ v, x v * (S * d v - E) ^ 2 :=
      sum_nonneg fun v _ => mul_nonneg (hx0 v) (sq_nonneg _)
    have hexp : ∑ v, x v * (S * d v - E) ^ 2 =
        S ^ 2 * ∑ v, x v * d v ^ 2 - 2 * S * E * E + E ^ 2 * S := by
      have : ∀ v, x v * (S * d v - E) ^ 2 =
          S ^ 2 * (x v * d v ^ 2) - 2 * S * E * (x v * d v) + E ^ 2 * x v := fun v => by ring
      simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rw [← hE, ← hS]
    nlinarith
  rw [edgeW_eq_cross, hEc]
  rcases hS0.lt_or_eq with hSpos | hSz
  · have h1 : E ^ 2 ≤ S * ∑ v, x v * d v ^ 2 := by
      have := (mul_nonneg_iff_of_pos_left hSpos).1 hCS
      linarith
    have h2 : E ^ 2 ≤ S ^ 2 * E / 2 := by nlinarith
    rcases hE0.lt_or_eq with hEpos | hEz
    · have : E ≤ S ^ 2 / 2 := by nlinarith
      linarith
    · rw [← hEz]; nlinarith [sq_nonneg S]
  · have hx : ∀ v, x v = 0 := fun v =>
      (sum_eq_zero_iff_of_nonneg fun w _ => hx0 w).1 hSz.symm v (mem_univ v)
    have : E = 0 := sum_eq_zero fun v _ => by simp [hx v]
    rw [this]; nlinarith [sq_nonneg S]

variable [DecidableEq V]

/-- **Lemma E, explicit bound.** If `I` is independent and `x(I) = 1/2 - t` with `t ≥ 0`, the half
`y = x` on `I` and `y = (t / x(R))·x` off `I` has edge weight at most `t·(1/2 - t) + t²/4`. -/
theorem exists_half_le_of_indep_bound (hG : G.CliqueFree 3) {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v)
    (hx1 : ∑ v, x v = 1) (I : Finset V) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) (t : ℝ)
    (ht0 : 0 ≤ t) (hxI : ∑ v ∈ I, x v = 1 / 2 - t) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ t * (1 / 2 - t) + t ^ 2 / 4 := by
  set a := ∑ v ∈ I, x v with ha
  set b := 1 / 2 + t with hb
  have hb0 : 0 < b := by linarith
  set μ := t / b with hμ
  have hμ0 : 0 ≤ μ := div_nonneg ht0 hb0.le
  have hμ1 : μ ≤ 1 := (div_le_one hb0).2 (by linarith)
  have hμb : μ * b = t := div_mul_cancel₀ t hb0.ne'
  set p : V → ℝ := fun v => if v ∈ I then x v else 0 with hp
  set r : V → ℝ := fun v => if v ∈ I then 0 else x v with hr
  have hp0 : ∀ v, 0 ≤ p v := fun v => by simp only [hp]; split_ifs <;> simp [hx0 v]
  have hr0 : ∀ v, 0 ≤ r v := fun v => by simp only [hr]; split_ifs <;> simp [hx0 v]
  have hpr : ∀ v, p v + r v = x v := fun v => by simp only [hp, hr]; split_ifs <;> simp
  have hps : ∑ v, p v = a := by simp only [hp, ha, sum_ite_mem, univ_inter]
  have hrs : ∑ v, r v = b := by
    have : ∑ v, p v + ∑ v, r v = 1 := by rw [← sum_add_distrib, ← hx1]; simp [hpr]
    linarith
  refine ⟨p + fun v => μ * r v, fun v => ?_, ?_, ?_⟩
  · have := hpr v
    have hrv := hr0 v
    simp only [Pi.add_apply]
    constructor
    · exact add_nonneg (hp0 v) (mul_nonneg hμ0 hrv)
    · nlinarith
  · simp only [Pi.add_apply]
    rw [sum_add_distrib, hps, ← mul_sum, hrs, hμb]; linarith
  · rw [edgeW_add, edgeW_smul,
      edgeW_eq_zero_of_indep I hI p (fun v hv => by simp [hp, hv])]
    have hM := edgeW_le_sq_div_four hG r hr0
    have hC := cross_le (G := G) p (fun v => μ * r v) hp0 (fun v => mul_nonneg hμ0 (hr0 v))
    rw [hrs] at hM
    rw [hps, ← mul_sum, hrs, hμb] at hC
    have hM' : μ ^ 2 * edgeW G r ≤ μ ^ 2 * (b ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left hM (sq_nonneg μ)
    have : μ ^ 2 * (b ^ 2 / 4) = t ^ 2 / 4 := by rw [← hμb]; ring
    rw [hxI] at hC
    linarith

/-- **Lemma E.** If an independent set carries at least `1/2 - 427/10000` of the weight, some half
has edge weight at most `1/50`. -/
theorem exists_half_le_of_indep (hG : G.CliqueFree 3) {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v)
    (hx1 : ∑ v, x v = 1) (I : Finset V) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hheavy : 1 / 2 - 427 / 10000 ≤ ∑ v ∈ I, x v) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧ edgeW G y ≤ 1 / 50 := by
  set a := ∑ v ∈ I, x v with ha
  rcases le_or_gt (1 / 2) a with hbig | hsmall
  · -- take the fraction `1/(2a)` of `I`
    have ha0 : 0 < a := by linarith
    set l := 1 / (2 * a) with hl
    have hl0 : 0 ≤ l := by positivity
    have hl1 : l ≤ 1 := by rw [hl, div_le_one (by positivity)]; linarith
    refine ⟨fun v => if v ∈ I then l * x v else 0, fun v => ?_, ?_, ?_⟩
    · show 0 ≤ (if v ∈ I then l * x v else 0) ∧ (if v ∈ I then l * x v else 0) ≤ x v
      split_ifs
      · exact ⟨mul_nonneg hl0 (hx0 v), by nlinarith [hx0 v]⟩
      · exact ⟨le_rfl, hx0 v⟩
    · rw [sum_ite_mem, univ_inter, ← mul_sum, ← ha, hl]
      field_simp
    · rw [edgeW_eq_zero_of_indep I hI _ (fun v hv => by simp [hv])]
      norm_num
  · obtain ⟨y, hy, hys, hyw⟩ :=
      exists_half_le_of_indep_bound hG hx0 hx1 I hI (1 / 2 - a) (by linarith) (by ring)
    refine ⟨y, hy, hys, hyw.trans ?_⟩
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 427 / 10000 - (1 / 2 - a) by linarith)
      (show (0 : ℝ) ≤ 6 / 10 - (1 / 2 - a) by linarith)]

/-- **Lemma E for the Grötzsch graph.** -/
theorem grotzsch_lemmaE (x : Fin 11 → ℝ) (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (I : Finset (Fin 11)) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ grotzsch.Adj u v)
    (hheavy : 1 / 2 - 427 / 10000 ≤ ∑ v ∈ I, x v) :
    ∃ y : Fin 11 → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW grotzsch y ≤ 1 / 50 :=
  exists_half_le_of_indep grotzsch_cliqueFree hx0 hx1 I hI hheavy

end Erdos128.Slab
