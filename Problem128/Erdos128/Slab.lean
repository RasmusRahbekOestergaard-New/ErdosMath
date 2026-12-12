import Mathlib

/-!
# Erdős Problem 128: the C₅ slab lemma

Let `H` be a triangle-free graph (a *template*) with vertex weights `x ≥ 0`, `∑ x = 1`. A *half*
is a weighting `y` with `0 ≤ y ≤ x` and `∑ y = 1/2`. Its edge weight is `e(y) = ∑_{uv ∈ E} y_u y_v`.
Blow-ups of `H` with class proportions `x` have a set of half the vertices spanning about
`e(y)·n²` edges, so the conjecture for blow-ups of `H` asks for a half with `e(y) ≤ 1/50`.

Fix an induced 5-cycle `C = c 0, …, c 4` in `H`. Every vertex outside `C` has at most two
neighbours on `C`, and two neighbours are never adjacent on `C`. Let `U` be the vertices outside
`C` with at most one neighbour on `C`. Put

* `ε = x(U)`;
* `B = ∑ x_u x_v` over ordered pairs `(u, v)` with `u ∈ U`, `v ∉ C`, `uv ∈ E`.

**Theorem** (`exists_half_le`). There is a half `y` with `e(y) ≤ max 0 (1/50 - 3ε/100) + B`.

**Corollary** (`exists_half_le_of_offCycle_le`). If the weight outside `C` is at most `3/100`,
there is a half with `e(y) ≤ 1/50`. So no counterexample lies within weight `3/100` of an
induced `C₅`, whatever the weights on the cycle are.

## Proof

1. *Folding.* Send `c k` to position `k : Fin 5` (arithmetic mod 5). Send a vertex outside `C` to a position `p`
   such that all its neighbours on `C` sit at `p ± 1` (`pos`, `cand`). A vertex with two
   neighbours `c (k-1), c (k+1)` has only `p = k`. A vertex with one neighbour has two
   choices, and one with none has five. Edges between two vertices that each have two
   neighbours on `C` always fold onto edges of `C₅`, because otherwise they would close a
   triangle. So an edge that does not fold onto an edge of `C₅` joins a vertex of `U` to a
   vertex outside `C` (`adj_cases`).
2. *Pull-back* (`pullback`). A half `z` of the folded `C₅` weights `m` gives the half
   `y v = x v · z (f v) / m (f v)` of `H` with `e(y) ≤ e_{C₅}(z) + B`.
3. *Averaging* (`exists_good_target`). The free choices are made so that `U` lands in
   positions `i, i+2`. Each vertex of `U` lands there for at least 3 of the 5 values of `i`,
   and every other vertex for 2. So some `i` has `m i + m (i+2) ≥ (2 + ε)/5`.
4. *The C₅ lemma* (`c5_lemma`). For `C₅` weights `m` with `m i + m (i+2) ≥ Q` for some `i`,
   there is a half `z` with `e_{C₅}(z) ≤ max 0 (1/50 - 3/20·(Q - 2/5))`.
-/

namespace Erdos128.Slab

open Finset

noncomputable section

/-! ### Positions on the 5-cycle -/

/-- A set of positions with no two cyclically consecutive ones. -/
def Indep (S : Finset (Fin 5)) : Prop := ∀ j : Fin 5, ¬ (j ∈ S ∧ j + 1 ∈ S)

instance (S : Finset (Fin 5)) : Decidable (Indep S) := by unfold Indep; infer_instance

/-- The positions `k` such that every element of `S` is a cycle-neighbour `k ± 1` of `k`. -/
def cand (S : Finset (Fin 5)) : Finset (Fin 5) :=
  univ.filter fun k => ∀ j ∈ S, j = k - 1 ∨ j = k + 1

/-- The position a vertex with cycle-neighbourhood `S` folds to, given the target `i`. It
prefers `i`, then `i + 2`. -/
def pos (S : Finset (Fin 5)) (i : Fin 5) : Fin 5 :=
  if i ∈ cand S then i else if i + 2 ∈ cand S then i + 2 else if i + 1 ∈ cand S then i + 1
  else if i + 3 ∈ cand S then i + 3 else i + 4

theorem pos_mem : ∀ S : Finset (Fin 5), Indep S → ∀ i, pos S i ∈ cand S := by decide

theorem shadow_form : ∀ S : Finset (Fin 5), Indep S → 2 ≤ S.card → ∃ k, S = {k - 1, k + 1} := by
  decide

theorem pos_shadow : ∀ k i : Fin 5, pos {k - 1, k + 1} i = k := by decide

theorem count_ge : ∀ S : Finset (Fin 5), Indep S →
    (if S.card ≤ 1 then 3 else 2) ≤ (univ.filter fun i => pos S i = i ∨ pos S i = i + 2).card := by
  decide

theorem shadow_adj : ∀ k k' : Fin 5, (k' = k + 1 ∨ k = k' + 1) ∨
    ∃ j : Fin 5, (j = k - 1 ∨ j = k + 1) ∧ (j = k' - 1 ∨ j = k' + 1) := by decide

theorem cyc_count : ∀ k : Fin 5, 2 ≤ (univ.filter fun i : Fin 5 => k = i ∨ k = i + 2).card := by
  decide

theorem ne_add_two : ∀ i : Fin 5, i ≠ i + 2 := by decide

/-! ### The C₅ lemma -/

/-- Edge weight of a weighting of `C₅`. -/
def e5 (z : Fin 5 → ℝ) : ℝ := ∑ j, z j * z (j + 1)

/-- The C₅ lemma with the largest non-adjacent pair at positions `0, 2`. -/
theorem c5_zero (m0 m1 m2 m3 m4 : ℝ) (h0 : 0 ≤ m0) (h1 : 0 ≤ m1) (h2 : 0 ≤ m2) (h3 : 0 ≤ m3)
    (h4 : 0 ≤ m4) (hs : m0 + m1 + m2 + m3 + m4 = 1)
    (hP1 : m1 + m3 ≤ m0 + m2) (hP4 : m4 + m1 ≤ m0 + m2) :
    ∃ z0 z1 z2 z3 z4 : ℝ, (0 ≤ z0 ∧ z0 ≤ m0) ∧ (0 ≤ z1 ∧ z1 ≤ m1) ∧ (0 ≤ z2 ∧ z2 ≤ m2) ∧
      (0 ≤ z3 ∧ z3 ≤ m3) ∧ (0 ≤ z4 ∧ z4 ≤ m4) ∧ z0 + z1 + z2 + z3 + z4 = 1 / 2 ∧
      z0 * z1 + z1 * z2 + z2 * z3 + z3 * z4 + z4 * z0 ≤
        max 0 (1 / 50 - 3 / 20 * (m0 + m2 - 2 / 5)) := by
  by_cases hP : 1 / 2 ≤ m0 + m2
  · by_cases h : 1 / 2 ≤ m0
    · refine ⟨1 / 2, 0, 0, 0, 0, ⟨by norm_num, h⟩, ⟨le_rfl, h1⟩, ⟨le_rfl, h2⟩, ⟨le_rfl, h3⟩,
        ⟨le_rfl, h4⟩, by norm_num, ?_⟩
      simp
    · refine ⟨m0, 0, 1 / 2 - m0, 0, 0, ⟨h0, le_rfl⟩, ⟨le_rfl, h1⟩, ⟨by linarith, by linarith⟩,
        ⟨le_rfl, h3⟩, ⟨le_rfl, h4⟩, by ring, ?_⟩
      simp
  · push Not at hP
    have key : (1 / 2 - (m0 + m2)) * ((m0 + m2) / 2) ≤ 1 / 50 - 3 / 20 * (m0 + m2 - 2 / 5) := by
      nlinarith [sq_nonneg (m0 + m2 - 2 / 5)]
    by_cases hle : m0 ≤ m2
    · refine ⟨m0, 0, m2, 0, 1 / 2 - (m0 + m2), ⟨h0, le_rfl⟩, ⟨le_rfl, h1⟩, ⟨h2, le_rfl⟩,
        ⟨le_rfl, h3⟩, ⟨by linarith, by linarith⟩, by ring, ?_⟩
      refine le_trans ?_ (le_max_right _ _)
      have : (1 / 2 - (m0 + m2)) * m0 ≤ (1 / 2 - (m0 + m2)) * ((m0 + m2) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    · push Not at hle
      refine ⟨m0, 0, m2, 1 / 2 - (m0 + m2), 0, ⟨h0, le_rfl⟩, ⟨le_rfl, h1⟩, ⟨h2, le_rfl⟩,
        ⟨by linarith, by linarith⟩, ⟨le_rfl, h4⟩, by ring, ?_⟩
      refine le_trans ?_ (le_max_right _ _)
      have : (1 / 2 - (m0 + m2)) * m2 ≤ (1 / 2 - (m0 + m2)) * ((m0 + m2) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith

theorem sum_five (f : Fin 5 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 := Fin.sum_univ_five f

/-- **The C₅ lemma.** If `m i₀ + m (i₀ + 2) ≥ Q` for some `i₀`, the `C₅` blow-up with weights
`m` has a half `z` with `e5 z ≤ max 0 (1/50 - 3/20·(Q - 2/5))`. -/
theorem c5_lemma (m : Fin 5 → ℝ) (hm0 : ∀ j, 0 ≤ m j) (hm1 : ∑ j, m j = 1) (i₀ : Fin 5) :
    ∃ z : Fin 5 → ℝ, (∀ j, 0 ≤ z j ∧ z j ≤ m j) ∧ ∑ j, z j = 1 / 2 ∧
      e5 z ≤ max 0 (1 / 50 - 3 / 20 * (m i₀ + m (i₀ + 2) - 2 / 5)) := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun j => m j + m (j + 2)) univ_nonempty
  set n : Fin 5 → ℝ := fun k => m (i + k) with hn
  have hsum : ∑ k, n k = 1 := by
    rw [← hm1]; exact Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun k => rfl)
  rw [sum_five] at hsum
  have e1 : i + 1 + 2 = i + 3 := by rw [add_assoc]; rfl
  have e4 : i + 4 + 2 = i + 1 := by rw [add_assoc]; rfl
  have hP1 := hi (i + 1) (mem_univ _)
  have hP4 := hi (i + 4) (mem_univ _)
  simp only [e1, e4] at hP1 hP4
  obtain ⟨z0, z1, z2, z3, z4, b0, b1, b2, b3, b4, hz, he⟩ :=
    c5_zero (n 0) (n 1) (n 2) (n 3) (n 4) (hm0 _) (hm0 _) (hm0 _) (hm0 _) (hm0 _) hsum
      (by simp only [hn, add_zero]; linarith) (by simp only [hn, add_zero]; linarith)
  set w : Fin 5 → ℝ := ![z0, z1, z2, z3, z4] with hw
  have hwn : ∀ k, 0 ≤ w k ∧ w k ≤ n k := by
    intro k; fin_cases k <;> simpa [hw]
  refine ⟨fun j => w (j - i), fun j => ?_, ?_, ?_⟩
  · have := hwn (j - i)
    simpa [hn, add_sub_cancel] using this
  · rw [show ∑ j, w (j - i) = ∑ k, w k from Fintype.sum_equiv (Equiv.subRight i) _ _
      (fun _ => rfl), sum_five]
    simpa [hw] using hz
  · have hrot : e5 (fun j => w (j - i)) = e5 w := by
      unfold e5
      refine Fintype.sum_equiv (Equiv.subRight i) _ _ (fun j => ?_)
      simp only [Equiv.subRight_apply]
      rw [show j + 1 - i = j - i + 1 by abel]
    rw [hrot]
    have hP0 := hi i₀ (mem_univ _)
    calc e5 w = z0 * z1 + z1 * z2 + z2 * z3 + z3 * z4 + z4 * z0 := by
          simp [e5, sum_five, hw]
      _ ≤ max 0 (1 / 50 - 3 / 20 * (n 0 + n 2 - 2 / 5)) := he
      _ ≤ max 0 (1 / 50 - 3 / 20 * (m i₀ + m (i₀ + 2) - 2 / 5)) := by
          apply max_le_max le_rfl
          simp only [hn, add_zero]
          linarith

/-! ### The template -/

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Edge weight `e(y) = ∑_{uv ∈ E} y_u y_v` (each edge once). -/
def edgeW (y : V → ℝ) : ℝ := (∑ u, ∑ v, if G.Adj u v then y u * y v else 0) / 2

/-- `c` is an induced 5-cycle `c 0 – c 1 – c 2 – c 3 – c 4 – c 0`. -/
structure IsInducedC5 (c : Fin 5 → V) : Prop where
  inj : Function.Injective c
  adj : ∀ i j, G.Adj (c i) (c j) ↔ (j = i + 1 ∨ i = j + 1)

variable (c : Fin 5 → V)

/-- The vertices of the cycle. -/
def cyc : Finset V := univ.image c

/-- The positions of the cycle-neighbours of `v`. -/
def nbrs (v : V) : Finset (Fin 5) := univ.filter fun j => G.Adj v (c j)

/-- Vertices outside the cycle with at most one neighbour on it. -/
def U : Finset V := univ.filter fun v => v ∉ cyc c ∧ (nbrs G c v).card ≤ 1

/-- `ε = x(U)`. -/
def eps (x : V → ℝ) : ℝ := ∑ v ∈ U G c, x v

/-- `B = ∑ x_u x_v` over ordered pairs with `u ∈ U`, `v ∉ C`, `u ~ v`. -/
def B (x : V → ℝ) : ℝ := ∑ u, ∑ v, if u ∈ U G c ∧ v ∉ cyc c ∧ G.Adj u v then x u * x v else 0

/-- The folding onto `C₅` for target position `i`. -/
noncomputable def fold (i : Fin 5) (v : V) : Fin 5 :=
  if v ∈ cyc c then Function.invFun c v else pos (nbrs G c v) i

variable {G c}

omit [Fintype V] [DecidableRel G.Adj] in
theorem not_triangle (hG : G.CliqueFree 3) {a b d : V} (hab : G.Adj a b) (had : G.Adj a d)
    (hbd : G.Adj b d) : False :=
  hG {a, b, d} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, had, hbd⟩)

omit [Fintype V] in
theorem nbrs_indep (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) (v : V) : Indep (nbrs G c v) := by
  rintro j ⟨h1, h2⟩
  simp only [nbrs, mem_filter, mem_univ, true_and] at h1 h2
  exact not_triangle hG h1 h2 ((hC.adj j (j + 1)).mpr (Or.inl rfl))

omit [Fintype V] in
theorem fold_cyc (hC : IsInducedC5 G c) (i k : Fin 5) : fold G c i (c k) = k := by
  simp [fold, cyc, Function.leftInverse_invFun hC.inj k]

omit [Fintype V] in
theorem fold_off {i : Fin 5} {v : V} (hv : v ∉ cyc c) : fold G c i v = pos (nbrs G c v) i := by
  simp [fold, hv]

omit [Fintype V] in
/-- An off-cycle vertex folds next to each of its cycle-neighbours. -/
theorem fold_next (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) (i : Fin 5) {v : V}
    (hv : v ∉ cyc c) {a : Fin 5} (ha : G.Adj v (c a)) :
    fold G c i v = a + 1 ∨ a = fold G c i v + 1 := by
  rw [fold_off hv]
  have hm := pos_mem _ (nbrs_indep hG hC v) i
  simp only [cand, mem_filter, mem_univ, true_and] at hm
  rcases hm a (by simp [nbrs, ha]) with h | h
  · left; rw [h]; abel
  · right; exact h

/-- Every edge either folds onto an edge of `C₅` or joins `U` to the outside of `C`. -/
theorem adj_cases (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) (i : Fin 5) {u v : V}
    (huv : G.Adj u v) :
    (fold G c i v = fold G c i u + 1 ∨ fold G c i u = fold G c i v + 1) ∨
      (u ∈ U G c ∧ v ∉ cyc c) ∨ (v ∈ U G c ∧ u ∉ cyc c) := by
  by_cases hu : u ∈ cyc c <;> by_cases hv : v ∈ cyc c
  · obtain ⟨a, -, rfl⟩ := mem_image.mp hu
    obtain ⟨b, -, rfl⟩ := mem_image.mp hv
    left; rw [fold_cyc hC, fold_cyc hC]; exact (hC.adj a b).mp huv
  · obtain ⟨a, -, rfl⟩ := mem_image.mp hu
    left; rw [fold_cyc hC]
    exact fold_next hG hC i hv huv.symm
  · obtain ⟨b, -, rfl⟩ := mem_image.mp hv
    left; rw [fold_cyc hC]
    exact (fold_next hG hC i hu huv).symm
  · by_cases hcu : (nbrs G c u).card ≤ 1
    · exact Or.inr (Or.inl ⟨by simp [U, hu, hcu], hv⟩)
    by_cases hcv : (nbrs G c v).card ≤ 1
    · exact Or.inr (Or.inr ⟨by simp [U, hv, hcv], hu⟩)
    push Not at hcu hcv
    obtain ⟨k, hk⟩ := shadow_form _ (nbrs_indep hG hC u) hcu
    obtain ⟨k', hk'⟩ := shadow_form _ (nbrs_indep hG hC v) hcv
    rw [fold_off hu, fold_off hv, hk, hk', pos_shadow, pos_shadow]
    rcases shadow_adj k k' with h | ⟨j, hj, hj'⟩
    · exact Or.inl h
    · exfalso
      have h1 : j ∈ nbrs G c u := by rw [hk]; rcases hj with rfl | rfl <;> simp
      have h2 : j ∈ nbrs G c v := by rw [hk']; rcases hj' with rfl | rfl <;> simp
      simp only [nbrs, mem_filter, mem_univ, true_and] at h1 h2
      exact not_triangle hG huv h1 h2

/-- Each vertex lands in positions `i, i+2` for at least 2 targets `i`, and vertices of `U`
for at least 3. -/
theorem count_target (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) (v : V) :
    ((if v ∈ U G c then 3 else 2 : ℕ) : ℝ) ≤
      ((univ.filter fun i => fold G c i v = i ∨ fold G c i v = i + 2).card : ℝ) := by
  norm_cast
  by_cases hv : v ∈ cyc c
  · obtain ⟨k, -, rfl⟩ := mem_image.mp hv
    have hU : c k ∉ U G c := by simp [U, hv]
    simp only [hU, if_false, fold_cyc hC]
    exact cyc_count k
  · simp only [fold_off hv]
    have hU : v ∈ U G c ↔ (nbrs G c v).card ≤ 1 := by simp [U, hv]
    have := count_ge _ (nbrs_indep hG hC v)
    by_cases h : (nbrs G c v).card ≤ 1
    · simpa [hU.mpr h, h] using this
    · simpa [mt hU.mp h, h] using this

/-- Folded weights for target `i`. -/
noncomputable def merged (x : V → ℝ) (i j : Fin 5) : ℝ :=
  ∑ v, if fold G c i v = j then x v else 0

theorem merged_nonneg {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (i j : Fin 5) :
    0 ≤ merged (G := G) (c := c) x i j :=
  sum_nonneg fun v _ => by split_ifs <;> simp [hx0 v]

theorem merged_sum {x : V → ℝ} (hx1 : ∑ v, x v = 1) (i : Fin 5) :
    ∑ j, merged (G := G) (c := c) x i j = 1 := by
  unfold merged; rw [sum_comm, ← hx1]
  exact sum_congr rfl fun v _ => by simp

/-- **Averaging.** Some target `i` has `m i + m (i+2) ≥ (2 + ε)/5`. -/
theorem exists_good_target (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) {x : V → ℝ}
    (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1) :
    ∃ i, (2 + eps G c x) / 5 ≤
      merged (G := G) (c := c) x i i + merged (G := G) (c := c) x i (i + 2) := by
  have hQ : ∀ i, merged (G := G) (c := c) x i i + merged (G := G) (c := c) x i (i + 2) =
      ∑ v, if fold G c i v = i ∨ fold G c i v = i + 2 then x v else 0 := by
    intro i
    unfold merged
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases h1 : fold G c i v = i
    · rw [if_pos (Or.inl h1), if_pos h1, if_neg (by rw [h1]; exact ne_add_two i), add_zero]
    · by_cases h2 : fold G c i v = i + 2 <;> simp [h1, h2]
  have htot : 2 + eps G c x ≤
      ∑ i, ∑ v, if fold G c i v = i ∨ fold G c i v = i + 2 then x v else 0 := by
    rw [sum_comm]
    have hpt : ∀ v, x v * ((if v ∈ U G c then 3 else 2 : ℕ) : ℝ) ≤
        ∑ i, if fold G c i v = i ∨ fold G c i v = i + 2 then x v else 0 := by
      intro v
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (count_target hG hC v) (hx0 v)
    refine le_trans (le_of_eq ?_) (sum_le_sum fun v _ => hpt v)
    have : ∀ v, x v * ((if v ∈ U G c then 3 else 2 : ℕ) : ℝ) =
        2 * x v + (if v ∈ U G c then x v else 0) := by
      intro v; split_ifs <;> push_cast <;> ring
    simp only [this, sum_add_distrib, ← mul_sum, hx1, eps, sum_ite_mem, univ_inter]
    ring
  by_contra hne
  push Not at hne
  have : ∑ i : Fin 5, (∑ v, if fold G c i v = i ∨ fold G c i v = i + 2 then x v else 0) <
      ∑ _i : Fin 5, (2 + eps G c x) / 5 :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => by rw [← hQ]; exact hne i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

/-- **Pull-back.** A half of the folded `C₅` gives a half of `G` with at most `B` more edge
weight. -/
theorem pullback (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) {x : V → ℝ}
    (hx0 : ∀ v, 0 ≤ x v) (i : Fin 5) (z : Fin 5 → ℝ)
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ merged (G := G) (c := c) x i j) (hzs : ∑ j, z j = 1 / 2) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ e5 z + B G c x := by
  set m := merged (G := G) (c := c) x i with hm
  set f := fold G c i with hf
  set y : V → ℝ := fun v => x v * z (f v) / m (f v) with hy
  have hy0 : ∀ v, 0 ≤ y v := fun v =>
    div_nonneg (mul_nonneg (hx0 v) (hz _).1) (merged_nonneg hx0 i _)
  have hyx : ∀ v, y v ≤ x v := by
    intro v
    rcases (merged_nonneg (G := G) (c := c) hx0 i (f v)).lt_or_eq with hpos | h0
    · rw [hy, div_le_iff₀ hpos]
      exact mul_le_mul_of_nonneg_left (hz _).2 (hx0 v)
    · have h0' : m (f v) = 0 := h0.symm
      simp only [hy, h0', div_zero]; exact hx0 v
  -- fibre sums of `y` are `z`
  have hfib : ∀ a, ∑ v, (if f v = a then y v else 0) = z a := by
    intro a
    have : ∀ v, (if f v = a then y v else 0) = (if f v = a then x v else 0) * (z a / m a) := by
      intro v; split_ifs with h
      · simp only [hy, h]; ring
      · simp
    simp only [this, ← sum_mul]
    change m a * (z a / m a) = z a
    rcases (merged_nonneg (G := G) (c := c) hx0 i a).lt_or_eq with hpos | h0
    · rw [← mul_div_assoc]; exact mul_div_cancel_left₀ (z a) hpos.ne'
    · have : z a = 0 := le_antisymm (h0 ▸ (hz a).2) (hz a).1
      simp [this]
  -- rearranging sums along the fibres
  have hL : ∀ φ : Fin 5 → ℝ, ∑ v, y v * φ (f v) = ∑ a, φ a * z a := by
    intro φ
    have : ∀ v, y v * φ (f v) = ∑ a, if f v = a then y v * φ a else 0 := by
      intro v; rw [sum_ite_eq]; simp
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← hfib a, mul_sum]
    exact sum_congr rfl fun v _ => by split_ifs <;> ring
  refine ⟨y, fun v => ⟨hy0 v, hyx v⟩, ?_, ?_⟩
  · rw [← hzs]
    calc ∑ v, y v = ∑ v, ∑ a, (if f v = a then y v else 0) := by
          refine sum_congr rfl fun v _ => ?_; rw [sum_ite_eq]; simp
      _ = ∑ a, ∑ v, (if f v = a then y v else 0) := sum_comm
      _ = ∑ a, z a := sum_congr rfl fun a _ => hfib a
  · -- pointwise splitting of each edge term
    set g : Fin 5 → Fin 5 → ℝ := fun a b => if b = a + 1 ∨ a = b + 1 then 1 else 0 with hg
    have hpt : ∀ u v, (if G.Adj u v then y u * y v else 0) ≤
        y u * (y v * g (f u) (f v)) +
        (if u ∈ U G c ∧ v ∉ cyc c ∧ G.Adj u v then x u * x v else 0) +
        (if v ∈ U G c ∧ u ∉ cyc c ∧ G.Adj v u then x v * x u else 0) := by
      intro u v
      have hg0 : 0 ≤ y u * (y v * g (f u) (f v)) :=
        mul_nonneg (hy0 u) (mul_nonneg (hy0 v) (by simp only [hg]; split_ifs <;> norm_num))
      have hb1 : 0 ≤ (if u ∈ U G c ∧ v ∉ cyc c ∧ G.Adj u v then x u * x v else 0) := by
        split_ifs <;> simp [mul_nonneg (hx0 u) (hx0 v)]
      have hb2 : 0 ≤ (if v ∈ U G c ∧ u ∉ cyc c ∧ G.Adj v u then x v * x u else 0) := by
        split_ifs <;> simp [mul_nonneg (hx0 v) (hx0 u)]
      have hyy : y u * y v ≤ x u * x v :=
        mul_le_mul (hyx u) (hyx v) (hy0 v) (hx0 u)
      by_cases huv : G.Adj u v
      · rw [if_pos huv]
        rcases adj_cases hG hC i huv with h | h | h
        · have : g (f u) (f v) = 1 := by simp only [hg, hf]; rw [if_pos h]
          rw [this, mul_one]; linarith
        · rw [if_pos ⟨h.1, h.2, huv⟩]; linarith
        · rw [if_pos (show v ∈ U G c ∧ u ∉ cyc c ∧ G.Adj v u from ⟨h.1, h.2, huv.symm⟩),
            mul_comm (x v)]; linarith
      · rw [if_neg huv]; linarith
    have hgood : ∑ u, ∑ v, y u * (y v * g (f u) (f v)) = 2 * e5 z := by
      have h1 : ∀ u, ∑ v, y u * (y v * g (f u) (f v)) = y u * ∑ b, g (f u) b * z b := by
        intro u; rw [← mul_sum, hL (fun b => g (f u) b)]
      simp only [h1]
      rw [hL (fun a => ∑ b, g a b * z b)]
      simp [e5, sum_five, hg]
      ring
    have hbad2 : ∑ u, ∑ v, (if v ∈ U G c ∧ u ∉ cyc c ∧ G.Adj v u then x v * x u else 0) =
        B G c x := by
      rw [sum_comm]; rfl
    have hsum := sum_le_sum fun u (_ : u ∈ univ) => sum_le_sum fun v (_ : v ∈ univ) => hpt u v
    simp only [sum_add_distrib] at hsum
    rw [hgood, hbad2] at hsum
    unfold edgeW
    have hB : (∑ u, ∑ v, if u ∈ U G c ∧ v ∉ cyc c ∧ G.Adj u v then x u * x v else 0) =
        B G c x := rfl
    rw [hB] at hsum
    linarith

/-- **The C₅ slab lemma.** For a triangle-free `G` with an induced 5-cycle `c` and weights `x`,
there is a half `y` with `e(y) ≤ max 0 (1/50 - 3ε/100) + B`. -/
theorem exists_half_le (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) (x : V → ℝ)
    (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ max 0 (1 / 50 - 3 / 100 * eps G c x) + B G c x := by
  obtain ⟨i, hi⟩ := exists_good_target hG hC hx0 hx1
  obtain ⟨z, hz, hzs, he⟩ := c5_lemma (merged (G := G) (c := c) x i) (merged_nonneg hx0 i)
    (merged_sum hx1 i) i
  obtain ⟨y, hy, hys, hyw⟩ := pullback hG hC hx0 i z hz hzs
  refine ⟨y, hy, hys, ?_⟩
  have := he.trans (max_le_max (le_refl (0 : ℝ)) (show 1 / 50 - 3 / 20 *
    (merged (G := G) (c := c) x i i + merged (G := G) (c := c) x i (i + 2) - 2 / 5) ≤
      1 / 50 - 3 / 100 * eps G c x by linarith))
  linarith

/-- **Corollary.** If at most `3/100` of the weight lies outside the induced 5-cycle, there is a
half with edge weight at most `1/50`. -/
theorem exists_half_le_of_offCycle_le (hG : G.CliqueFree 3) (hC : IsInducedC5 G c)
    (x : V → ℝ) (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (hW : ∑ v ∈ univ.filter (· ∉ cyc c), x v ≤ 3 / 100) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧ edgeW G y ≤ 1 / 50 := by
  obtain ⟨y, hy, hys, hyw⟩ := exists_half_le hG hC x hx0 hx1
  refine ⟨y, hy, hys, hyw.trans ?_⟩
  set W := ∑ v ∈ univ.filter (· ∉ cyc c), x v with hWdef
  have hε0 : 0 ≤ eps G c x := sum_nonneg fun v _ => hx0 v
  have hεW : eps G c x ≤ W := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro v hv; simp only [U, mem_filter, mem_univ, true_and] at hv; simp [hv.1]
    · intro v _ _; exact hx0 v
  have hBle : B G c x ≤ eps G c x * W := by
    have hpt : ∀ u v, (if u ∈ U G c ∧ v ∉ cyc c ∧ G.Adj u v then x u * x v else 0) ≤
        (if u ∈ U G c then x u else 0) * (if v ∉ cyc c then x v else 0) := by
      intro u v
      by_cases h1 : u ∈ U G c <;> by_cases h2 : v ∉ cyc c <;> by_cases h3 : G.Adj u v <;>
        simp [h1, h2, h3, mul_nonneg (hx0 u) (hx0 v)]
    calc B G c x ≤ ∑ u, ∑ v, (if u ∈ U G c then x u else 0) * (if v ∉ cyc c then x v else 0) :=
          sum_le_sum fun u _ => sum_le_sum fun v _ => hpt u v
      _ = eps G c x * W := by
          simp only [← mul_sum, ← sum_mul, eps, hWdef, sum_ite_mem, univ_inter, sum_filter]
  have hmax : max 0 (1 / 50 - 3 / 100 * eps G c x) = 1 / 50 - 3 / 100 * eps G c x :=
    max_eq_right (by linarith)
  rw [hmax]
  nlinarith

end

end Erdos128.Slab
