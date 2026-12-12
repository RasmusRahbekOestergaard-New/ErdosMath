import Erdos128.Slab

/-!
# Erdős Problem 128: folding lemmas and the strengthened slab lemma

Setting and notation as in `Erdos128.Slab`: `G` is a graph on a finite type, `x ≥ 0` are
weights with `∑ x = 1`, a *half* is `y` with `0 ≤ y ≤ x` and `∑ y = 1/2`, and `edgeW G y` is
its edge weight.

## Main results

* `exists_half_fold` (**fold lemma**). For *any* map `f : V → Fin 5` and any `i₀`, some half has
  `edgeW ≤ max 0 (1/50 - 3/20·(m i₀ + m (i₀+2) - 2/5)) + badIn f univ`. Here `m` is the folded
  weight and `badIn` the weight of the edges that `f` does not send to edges of `C₅`.
* `exists_half_le_of_hom`: a homomorphism to `C₅` gives a half with `edgeW ≤ 1/50` (weighted
  blow-up version of `Erdos128.not_denseOnHalves_of_hom_cycleGraph`).
* `exists_half_avg_le` (**averaging lemma**). For any ten folds, one per target `i`, satisfying the
  feasibility condition `Feasible`, if `∑ᵢ (mᵢ i + mᵢ (i+2)) ≥ 2 + e` then some half has
  `edgeW ≤ 1/50 - 3e/100 - e²/50 + Bbar`. Here `Bbar` is the average weight of bad edges inside
  the ten halves.
* `exists_half_le_strong` (**strengthened slab lemma**, README §7). For a triangle-free `G`, an
  induced 5-cycle and any leans `σ`, the folds `lfold σ i` give
  `edgeW ≤ 1/50 - 3ε*/100 - ε*²/50 + Bbar`, where `ε* = x(singles) + 3·x(free)`.
-/

namespace Erdos128.Slab

open Finset

noncomputable section

/-! ### Folding onto `C₅` -/

/-- Adjacency in `C₅`. -/
def cycAdj (a b : Fin 5) : Prop := b = a + 1 ∨ a = b + 1

instance (a b : Fin 5) : Decidable (cycAdj a b) := by unfold cycAdj; infer_instance

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Weight that the fold `f` sends to position `j`. -/
def mass (f : V → Fin 5) (x : V → ℝ) (j : Fin 5) : ℝ := ∑ v, if f v = j then x v else 0

/-- Weight of the edges with both ends folded into `used` that `f` does not send to edges of
`C₅` (each edge counted once). -/
def badIn (f : V → Fin 5) (used : Finset (Fin 5)) (x : V → ℝ) : ℝ :=
  (∑ u, ∑ v, if G.Adj u v ∧ ¬ cycAdj (f u) (f v) ∧ f u ∈ used ∧ f v ∈ used then x u * x v
    else 0) / 2

variable {G}

omit [DecidableEq V] in
theorem mass_nonneg {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (f : V → Fin 5) (j : Fin 5) :
    0 ≤ mass f x j :=
  sum_nonneg fun v _ => by split_ifs <;> simp [hx0 v]

omit [DecidableEq V] in
theorem mass_sum {x : V → ℝ} (hx1 : ∑ v, x v = 1) (f : V → Fin 5) : ∑ j, mass f x j = 1 := by
  unfold mass; rw [sum_comm, ← hx1]
  exact sum_congr rfl fun v _ => by simp

omit [DecidableEq V] in
/-- Some pair of non-adjacent positions carries at least `2/5`. -/
theorem exists_pair_ge {x : V → ℝ} (hx1 : ∑ v, x v = 1) (f : V → Fin 5) :
    ∃ i, 2 / 5 ≤ mass f x i + mass f x (i + 2) := by
  have hs := mass_sum hx1 f
  rw [sum_five] at hs
  by_contra h
  push Not at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp only [show (0 : Fin 5) + 2 = 2 from rfl, show (1 : Fin 5) + 2 = 3 from rfl,
    show (2 : Fin 5) + 2 = 4 from rfl, show (3 : Fin 5) + 2 = 0 from rfl,
    show (4 : Fin 5) + 2 = 1 from rfl] at h0 h1 h2 h3 h4
  linarith

omit [DecidableEq V] in
theorem sum_fiber_mul (f : V → Fin 5) (y : V → ℝ) (φ : Fin 5 → ℝ) :
    ∑ v, y v * φ (f v) = ∑ a, φ a * ∑ v, if f v = a then y v else 0 := by
  have : ∀ v, y v * φ (f v) = ∑ a, if f v = a then y v * φ a else 0 := by
    intro v; rw [sum_ite_eq]; simp
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun v _ => by split_ifs <;> ring

omit [DecidableEq V] in
/-- **Pull-back along any fold.** A half `z` of the folded weights gives a half of `G` whose
edge weight exceeds `e5 z` by at most the bad edges inside the support of `z`. -/
theorem pullback_gen {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (f : V → Fin 5) (z : Fin 5 → ℝ)
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ mass f x j) (hzs : ∑ j, z j = 1 / 2)
    (used : Finset (Fin 5)) (hused : ∀ j, z j ≠ 0 → j ∈ used) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ e5 z + badIn G f used x := by
  set m := mass f x with hm
  set y : V → ℝ := fun v => x v * z (f v) / m (f v) with hy
  have hy0 : ∀ v, 0 ≤ y v := fun v =>
    div_nonneg (mul_nonneg (hx0 v) (hz _).1) (mass_nonneg hx0 f _)
  have hyx : ∀ v, y v ≤ x v := by
    intro v
    rcases (mass_nonneg hx0 f (f v)).lt_or_eq with hpos | h0
    · rw [hy, div_le_iff₀ hpos]
      exact mul_le_mul_of_nonneg_left (hz _).2 (hx0 v)
    · have h0' : m (f v) = 0 := h0.symm
      simp only [hy, h0', div_zero]; exact hx0 v
  have hyz : ∀ v, z (f v) = 0 → y v = 0 := fun v h => by simp [hy, h]
  have hfib : ∀ a, ∑ v, (if f v = a then y v else 0) = z a := by
    intro a
    have : ∀ v, (if f v = a then y v else 0) = (if f v = a then x v else 0) * (z a / m a) := by
      intro v; split_ifs with h
      · simp only [hy, h]; ring
      · simp
    simp only [this, ← sum_mul]
    change m a * (z a / m a) = z a
    rcases (mass_nonneg hx0 f a).lt_or_eq with hpos | h0
    · rw [← mul_div_assoc]; exact mul_div_cancel_left₀ (z a) hpos.ne'
    · have : z a = 0 := le_antisymm (h0 ▸ (hz a).2) (hz a).1
      simp [this]
  have hL : ∀ φ : Fin 5 → ℝ, ∑ v, y v * φ (f v) = ∑ a, φ a * z a := by
    intro φ; rw [sum_fiber_mul]; exact sum_congr rfl fun a _ => by rw [hfib a]
  refine ⟨y, fun v => ⟨hy0 v, hyx v⟩, ?_, ?_⟩
  · rw [← hzs]
    calc ∑ v, y v = ∑ v, ∑ a, (if f v = a then y v else 0) := by
          refine sum_congr rfl fun v _ => ?_; rw [sum_ite_eq]; simp
      _ = ∑ a, ∑ v, (if f v = a then y v else 0) := sum_comm
      _ = ∑ a, z a := sum_congr rfl fun a _ => hfib a
  · set g : Fin 5 → Fin 5 → ℝ := fun a b => if cycAdj a b then 1 else 0 with hg
    have hpt : ∀ u v, (if G.Adj u v then y u * y v else 0) ≤
        y u * (y v * g (f u) (f v)) +
        (if G.Adj u v ∧ ¬ cycAdj (f u) (f v) ∧ f u ∈ used ∧ f v ∈ used then x u * x v
          else 0) := by
      intro u v
      have hg0 : 0 ≤ y u * (y v * g (f u) (f v)) :=
        mul_nonneg (hy0 u) (mul_nonneg (hy0 v) (by simp only [hg]; split_ifs <;> norm_num))
      have hb : 0 ≤ (if G.Adj u v ∧ ¬ cycAdj (f u) (f v) ∧ f u ∈ used ∧ f v ∈ used then
          x u * x v else 0) := by
        split_ifs <;> simp [mul_nonneg (hx0 u) (hx0 v)]
      have hyy : y u * y v ≤ x u * x v := mul_le_mul (hyx u) (hyx v) (hy0 v) (hx0 u)
      by_cases huv : G.Adj u v
      · rw [if_pos huv]
        by_cases hc : cycAdj (f u) (f v)
        · have : g (f u) (f v) = 1 := by simp only [hg]; rw [if_pos hc]
          rw [this, mul_one]; linarith
        by_cases hu : f u ∈ used
        · by_cases hv : f v ∈ used
          · rw [if_pos ⟨huv, hc, hu, hv⟩]; linarith
          · have : y v = 0 := hyz v (by by_contra h; exact hv (hused _ h))
            rw [this, mul_zero]; linarith
        · have : y u = 0 := hyz u (by by_contra h; exact hu (hused _ h))
          rw [this, zero_mul]; linarith
      · rw [if_neg huv]; linarith
    have hgood : ∑ u, ∑ v, y u * (y v * g (f u) (f v)) = 2 * e5 z := by
      have h1 : ∀ u, ∑ v, y u * (y v * g (f u) (f v)) = y u * ∑ b, g (f u) b * z b := by
        intro u; rw [← mul_sum, hL (fun b => g (f u) b)]
      simp only [h1]
      rw [hL (fun a => ∑ b, g a b * z b)]
      simp [e5, sum_five, hg, cycAdj]
      ring
    have hsum := sum_le_sum fun u (_ : u ∈ univ) => sum_le_sum fun v (_ : v ∈ univ) => hpt u v
    simp only [sum_add_distrib] at hsum
    rw [hgood] at hsum
    unfold edgeW badIn
    linarith

omit [DecidableEq V] in
/-- **Fold lemma.** For any map `f : V → Fin 5` and any position `i₀`, some half has edge weight
at most `max 0 (1/50 - 3/20·(m i₀ + m (i₀+2) - 2/5))` plus the weight of the edges that `f` does
not send to edges of `C₅`. -/
theorem exists_half_fold {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (f : V → Fin 5) (i₀ : Fin 5) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ max 0 (1 / 50 - 3 / 20 * (mass f x i₀ + mass f x (i₀ + 2) - 2 / 5)) +
        badIn G f univ x := by
  obtain ⟨z, hz, hzs, he⟩ := c5_lemma (mass f x) (mass_nonneg hx0 f) (mass_sum hx1 f) i₀
  obtain ⟨y, hy, hys, hyw⟩ := pullback_gen (G := G) hx0 f z hz hzs univ (fun j _ => mem_univ j)
  exact ⟨y, hy, hys, by linarith⟩

omit [DecidableEq V] in
/-- If the fold has no bad edge of positive weight, some half has edge weight at most `1/50`. -/
theorem exists_half_le_of_badIn_eq_zero {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v)
    (hx1 : ∑ v, x v = 1) (f : V → Fin 5) (hbad : badIn G f univ x = 0) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧ edgeW G y ≤ 1 / 50 := by
  obtain ⟨i₀, hi₀⟩ := exists_pair_ge hx1 f
  obtain ⟨y, hy, hys, hyw⟩ := exists_half_fold (G := G) hx0 hx1 f i₀
  refine ⟨y, hy, hys, hyw.trans ?_⟩
  rw [hbad, add_zero]
  exact max_le (by norm_num) (by linarith)

omit [DecidableEq V] in
/-- **Homomorphisms to `C₅`** (weighted version). If every edge of `G` folds onto an edge of
`C₅`, every weighting has a half with edge weight at most `1/50`. -/
theorem exists_half_le_of_hom {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (f : V → Fin 5) (hf : ∀ u v, G.Adj u v → cycAdj (f u) (f v)) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧ edgeW G y ≤ 1 / 50 := by
  refine exists_half_le_of_badIn_eq_zero hx0 hx1 f ?_
  unfold badIn
  rw [div_eq_zero_iff]; left
  refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
  rw [if_neg]
  rintro ⟨h, hc, -⟩
  exact hc (hf u v h)

/-! ### The averaging lemma -/

/-- Weight of the two full classes `i, i+2` of the fold `f`. -/
def pairW (f : V → Fin 5) (x : V → ℝ) (i : Fin 5) : ℝ := mass f x i + mass f x (i + 2)

/-- Feasibility of the ten halves: for each target `i`, the missing weight `1/2 - P_i` is
nonnegative and fits into each of the classes `i+3`, `i+4`. -/
def Feasible (π : Fin 5 → V → Fin 5) (x : V → ℝ) : Prop :=
  ∀ i, 0 ≤ 1 / 2 - pairW (π i) x i ∧ 1 / 2 - pairW (π i) x i ≤ mass (π i) x (i + 3) ∧
    1 / 2 - pairW (π i) x i ≤ mass (π i) x (i + 4)

variable (G) in
/-- Average weight of the bad edges inside the ten halves. -/
def Bbar (π : Fin 5 → V → Fin 5) (x : V → ℝ) : ℝ :=
  (∑ i, (badIn G (π i) {i, i + 2, i + 3} x + badIn G (π i) {i, i + 2, i + 4} x)) / 10

omit [DecidableEq V] in
/-- One of the ten halves: classes `i`, `i+2` whole, and `1/2 - P_i` from class `i+3` (if `b`)
or `i+4` (if not). -/
theorem half_target {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (f : V → Fin 5) (i : Fin 5) (b : Bool)
    (ht0 : 0 ≤ 1 / 2 - pairW f x i) (ht3 : 1 / 2 - pairW f x i ≤ mass f x (i + 3))
    (ht4 : 1 / 2 - pairW f x i ≤ mass f x (i + 4)) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ (1 / 2 - pairW f x i) * (if b then mass f x (i + 2) else mass f x i) +
        badIn G f (if b then {i, i + 2, i + 3} else {i, i + 2, i + 4}) x := by
  set m := mass f x with hm
  set t := 1 / 2 - pairW f x i with ht
  set w : Fin 5 → ℝ := ![m i, 0, m (i + 2), if b then t else 0, if b then 0 else t] with hw
  have hm0 : ∀ j, 0 ≤ m j := mass_nonneg hx0 f
  have hwm : ∀ k, 0 ≤ w k ∧ w k ≤ m (i + k) := by
    intro k
    fin_cases k <;> cases b <;>
      simp [hw, hm0, ht0, ht3, ht4]
  have hsupp : ∀ k, w k ≠ 0 →
      i + k ∈ (if b then ({i, i + 2, i + 3} : Finset (Fin 5)) else {i, i + 2, i + 4}) := by
    intro k hk
    fin_cases k <;> cases b <;> simp_all
  set z : Fin 5 → ℝ := fun j => w (j - i) with hz
  have hzm : ∀ j, 0 ≤ z j ∧ z j ≤ m j := by
    intro j
    have := hwm (j - i)
    simpa [hz, add_sub_cancel] using this
  have hzs : ∑ j, z j = 1 / 2 := by
    rw [show ∑ j, z j = ∑ k, w k from Fintype.sum_equiv (Equiv.subRight i) _ _ (fun _ => rfl),
      sum_five]
    cases b <;> simp [hw, ht, pairW, hm]
  have hused : ∀ j, z j ≠ 0 →
      j ∈ (if b then ({i, i + 2, i + 3} : Finset (Fin 5)) else {i, i + 2, i + 4}) := by
    intro j hj
    have := hsupp (j - i) hj
    simpa [add_sub_cancel] using this
  obtain ⟨y, hy, hys, hyw⟩ := pullback_gen (G := G) hx0 f z hzm hzs _ hused
  refine ⟨y, hy, hys, hyw.trans (le_of_eq ?_)⟩
  congr 1
  have hrot : e5 z = e5 w := by
    unfold e5
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ (fun j => ?_)
    simp only [hz, Equiv.subRight_apply]
    rw [show j + 1 - i = j - i + 1 by abel]
  rw [hrot]
  cases b
  · simp [e5, sum_five, hw]
  · simp [e5, sum_five, hw]; ring

omit [DecidableEq V] in
/-- **Averaging over the ten halves.** -/
theorem exists_half_avg {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (π : Fin 5 → V → Fin 5)
    (hF : Feasible π x) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ (∑ i, (1 / 2 - pairW (π i) x i) * pairW (π i) x i) / 10 + Bbar G π x := by
  set cost : Fin 5 → Bool → ℝ := fun i b =>
    (1 / 2 - pairW (π i) x i) * (if b then mass (π i) x (i + 2) else mass (π i) x i) +
      badIn G (π i) (if b then {i, i + 2, i + 3} else {i, i + 2, i + 4}) x with hcost
  have key : ∀ i b, ∃ y : V → ℝ, ((∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2) ∧
      edgeW G y ≤ cost i b := by
    intro i b
    obtain ⟨y, hy, hys, hyw⟩ := half_target (G := G) hx0 (π i) i b (hF i).1 (hF i).2.1 (hF i).2.2
    exact ⟨y, ⟨hy, hys⟩, hyw⟩
  choose Y hY hYw using key
  set R := (∑ i, (1 / 2 - pairW (π i) x i) * pairW (π i) x i) / 10 + Bbar G π x with hR
  by_contra hne
  push Not at hne
  have hlt : ∀ i, 2 * R < cost i true + cost i false := fun i => by
    have h1 := hne (Y i true) (hY i true).1 (hY i true).2
    have h2 := hne (Y i false) (hY i false).1 (hY i false).2
    linarith [hYw i true, hYw i false]
  have hsum : ∑ _i : Fin 5, 2 * R < ∑ i, (cost i true + cost i false) :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => hlt i
  have hcalc : ∑ i, (cost i true + cost i false) = 10 * R := by
    simp only [hcost, hR, Bbar, pairW, if_true, Bool.false_eq_true, if_false]
    rw [mul_add, mul_div_cancel₀ _ (by norm_num : (10 : ℝ) ≠ 0),
      mul_div_cancel₀ _ (by norm_num : (10 : ℝ) ≠ 0), ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

/-- Jensen for the concave `(1/2 - P)P`, together with `∑ P ≥ 2 + e`. -/
theorem avg_bound (P : Fin 5 → ℝ) (e : ℝ) (he : 0 ≤ e) (hs : 2 + e ≤ ∑ i, P i) :
    (∑ i, (1 / 2 - P i) * P i) / 10 ≤ 1 / 50 - 3 / 100 * e - e ^ 2 / 50 := by
  rw [sum_five] at hs ⊢
  nlinarith [sq_nonneg (P 0 - P 1), sq_nonneg (P 0 - P 2), sq_nonneg (P 0 - P 3),
    sq_nonneg (P 0 - P 4), sq_nonneg (P 1 - P 2), sq_nonneg (P 1 - P 3), sq_nonneg (P 1 - P 4),
    sq_nonneg (P 2 - P 3), sq_nonneg (P 2 - P 4), sq_nonneg (P 3 - P 4),
    mul_nonneg (sub_nonneg.mpr hs)
      (show (0 : ℝ) ≤ P 0 + P 1 + P 2 + P 3 + P 4 + 2 + e - 5 / 2 by linarith)]

omit [DecidableEq V] in
/-- **Averaging lemma.** For feasible folds with `∑ᵢ P_i ≥ 2 + e`, some half has edge weight at
most `1/50 - 3e/100 - e²/50 + Bbar`. -/
theorem exists_half_avg_le {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (π : Fin 5 → V → Fin 5)
    (hF : Feasible π x) (e : ℝ) (he : 0 ≤ e) (hs : 2 + e ≤ ∑ i, pairW (π i) x i) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ 1 / 50 - 3 / 100 * e - e ^ 2 / 50 + Bbar G π x := by
  obtain ⟨y, hy, hys, hyw⟩ := exists_half_avg (G := G) hx0 π hF
  exact ⟨y, hy, hys, hyw.trans (by linarith [avg_bound (fun i => pairW (π i) x i) e he hs])⟩

/-! ### The strengthened slab lemma -/

/-- Fold position with a lean `s`: the candidate positions are tried in the order `i`, `i+2`
(both possible: the lean decides), `i+1`, `i+3`, `i+4`. -/
def pos2 (S : Finset (Fin 5)) (i : Fin 5) (s : Bool) : Fin 5 :=
  if i ∈ cand S ∧ i + 2 ∈ cand S then (if s then i else i + 2)
  else if i ∈ cand S then i else if i + 2 ∈ cand S then i + 2
  else if i + 1 ∈ cand S then i + 1 else if i + 3 ∈ cand S then i + 3 else i + 4

/-- The fold respects the cycle: every cycle-neighbour sits next to the chosen position. -/
theorem pos2_mem : ∀ S : Finset (Fin 5), Indep S → ∀ i s, pos2 S i s ∈ cand S := by decide

/-- A single (one cycle-neighbour) never lands in a partial class `i+3`, `i+4`: it is in a full
class or parked in the unused class `i+1`. -/
theorem pos2_single : ∀ S : Finset (Fin 5), S.card = 1 → ∀ i s,
    pos2 S i s = i ∨ pos2 S i s = i + 2 ∨ pos2 S i s = i + 1 := by decide

theorem pos2_count : ∀ S : Finset (Fin 5), Indep S → ∀ s : Bool,
    (if S.card = 0 then 5 else if S.card = 1 then 3 else 2) ≤
      (univ.filter fun i => pos2 S i s = i ∨ pos2 S i s = i + 2).card := by decide

variable (G) in
/-- The fold for target `i` with leans `σ`. -/
def lfold (c : Fin 5 → V) (σ : V → Bool) (i : Fin 5) (v : V) : Fin 5 :=
  if v ∈ cyc c then Function.invFun c v else pos2 (nbrs G c v) i (σ v)

variable (G) in
/-- `ε* = x(singles) + 3·x(free)`. -/
def epsStar (c : Fin 5 → V) (x : V → ℝ) : ℝ :=
  ∑ v ∈ U G c, (if (nbrs G c v).card = 0 then 3 else 1) * x v

theorem lfold_count (hG : G.CliqueFree 3) {c : Fin 5 → V} (hC : IsInducedC5 G c) (σ : V → Bool)
    (v : V) :
    ((2 + if v ∈ U G c then (if (nbrs G c v).card = 0 then 3 else 1) else 0 : ℕ) : ℝ) ≤
      ((univ.filter fun i => lfold G c σ i v = i ∨ lfold G c σ i v = i + 2).card : ℝ) := by
  norm_cast
  by_cases hv : v ∈ cyc c
  · obtain ⟨k, -, rfl⟩ := mem_image.mp hv
    have hU : c k ∉ U G c := by simp [U, hv]
    have hl : ∀ i, lfold G c σ i (c k) = k := fun i => by
      simp [lfold, cyc, Function.leftInverse_invFun hC.inj k]
    simp only [hU, if_false, add_zero, hl]
    exact cyc_count k
  · have hl : ∀ i, lfold G c σ i v = pos2 (nbrs G c v) i (σ v) := fun i => by simp [lfold, hv]
    simp only [hl]
    have hU : v ∈ U G c ↔ (nbrs G c v).card ≤ 1 := by simp [U, hv]
    have := pos2_count _ (nbrs_indep hG hC v) (σ v)
    by_cases h0 : (nbrs G c v).card = 0
    · simpa [hU.mpr (by omega), h0] using this
    by_cases h1 : (nbrs G c v).card = 1
    · simpa [hU.mpr (by omega), h1] using this
    · simpa [mt hU.mp (by omega), h0, h1] using this

theorem sum_pairW_ge (hG : G.CliqueFree 3) {c : Fin 5 → V} (hC : IsInducedC5 G c)
    (σ : V → Bool) {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1) :
    2 + epsStar G c x ≤ ∑ i, pairW (lfold G c σ i) x i := by
  have hQ : ∀ i, pairW (lfold G c σ i) x i =
      ∑ v, if lfold G c σ i v = i ∨ lfold G c σ i v = i + 2 then x v else 0 := by
    intro i
    unfold pairW mass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases h1 : lfold G c σ i v = i
    · rw [if_pos (Or.inl h1), if_pos h1, if_neg (by rw [h1]; exact ne_add_two i), add_zero]
    · by_cases h2 : lfold G c σ i v = i + 2 <;> simp [h1, h2]
  simp only [hQ]
  rw [sum_comm]
  have hpt : ∀ v, x v * ((2 + if v ∈ U G c then (if (nbrs G c v).card = 0 then 3 else 1)
      else 0 : ℕ) : ℝ) ≤
      ∑ i, if lfold G c σ i v = i ∨ lfold G c σ i v = i + 2 then x v else 0 := by
    intro v
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (lfold_count hG hC σ v) (hx0 v)
  refine le_trans (le_of_eq ?_) (sum_le_sum fun v _ => hpt v)
  have : ∀ v, x v * ((2 + if v ∈ U G c then (if (nbrs G c v).card = 0 then 3 else 1)
      else 0 : ℕ) : ℝ) =
      2 * x v + (if v ∈ U G c then (if (nbrs G c v).card = 0 then 3 else 1) * x v else 0) := by
    intro v; split_ifs <;> push_cast <;> ring
  simp only [this, sum_add_distrib, ← mul_sum, hx1, epsStar, sum_ite_mem, univ_inter]
  ring

/-- **Strengthened slab lemma.** Let `G` be triangle-free with an induced 5-cycle `c`, choose a
lean `σ v` for every vertex, and assume the ten halves built from the folds `lfold G c σ i` are
feasible. Then some half has edge weight at most `1/50 - 3ε*/100 - ε*²/50 + Bbar`, where
`ε* = x(singles) + 3·x(free)` and `Bbar` is the average weight of bad edges inside the ten
halves. -/
theorem exists_half_le_strong (hG : G.CliqueFree 3) {c : Fin 5 → V} (hC : IsInducedC5 G c)
    (σ : V → Bool) (x : V → ℝ) (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (hF : Feasible (lfold G c σ) x) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ 1 / 50 - 3 / 100 * epsStar G c x - epsStar G c x ^ 2 / 50 +
        Bbar G (lfold G c σ) x := by
  have he : 0 ≤ epsStar G c x :=
    sum_nonneg fun v _ => mul_nonneg (by split_ifs <;> norm_num) (hx0 v)
  exact exists_half_avg_le hx0 _ hF _ he (sum_pairW_ge hG hC σ hx0 hx1)

end

end Erdos128.Slab
