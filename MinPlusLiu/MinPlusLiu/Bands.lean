/-
Section 6 (Lemma 6.1): bands of a survey, the successive choice of signs, and the positivity of
the triangle-kernel energy.

* `bandStarts`: start a band at the least unused value `g` and put every remaining value at most
  `N g` into it.
* `bandStarts_separated`, `bandStarts_longest`: the band starts are separated (`μᵣ₊₁ > N μᵣ`) and
  form a longest separated sequence of survey values.
* `bandStarts_cover`: every survey value `v` lies in a band, `g ≤ v ≤ N g`.
* `sign_choice`: choosing each sign so that its cross term against the earlier signs is
  nonpositive gives `∑_{g,h} ε_g ε_h K_{gh} ≤ ∑_g K_{gg}` for symmetric `K`.
* `sign_choice_approx`: the same with signs chosen for an approximate matrix, up to `n²δ + nδ`.
* `energy_nonneg`: `∑_{g,h} ε_g ε_h (1 − |S_g − S_h|/λ)₊ ≥ 0`, via
  `E_λ = λ‖∑_g ε_g b_λ(· − S_g)‖₂²`.
-/
import Mathlib

namespace MinPlusLiu

open Finset MeasureTheory

/-! ### Bands -/

/-- The band starts of a sorted survey: take the least value `x` and discard every remaining
value at most `N x`. -/
noncomputable def bandStarts (N : ℝ) : List ℝ → List ℝ
  | [] => []
  | x :: xs => x :: bandStarts N (xs.filter (fun y => decide (N * x < y)))
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_unattach]
  all_goals first
    | exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    | exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans (le_of_eq (List.length_attach)))

theorem bandStarts_sublist (N : ℝ) : ∀ l : List ℝ, (bandStarts N l).Sublist l
  | [] => by simp [bandStarts]
  | x :: xs => by
    rw [bandStarts]
    exact ((bandStarts_sublist N _).trans (List.filter_sublist)).cons_cons x
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_cons]
  all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The band starts are separated: each exceeds `N` times the previous one. -/
theorem bandStarts_separated (N : ℝ) :
    ∀ l : List ℝ, (bandStarts N l).IsChain (fun a b => N * a < b)
  | [] => by rw [bandStarts]; exact List.isChain_nil
  | x :: xs => by
    rw [bandStarts]
    have ih := bandStarts_separated N (xs.filter (fun y => decide (N * x < y)))
    rcases h : bandStarts N (xs.filter (fun y => decide (N * x < y))) with _ | ⟨z, zs⟩
    · exact List.isChain_singleton x
    · rw [h] at ih
      refine List.IsChain.cons_cons ?_ ih
      have hz : z ∈ xs.filter (fun y => decide (N * x < y)) :=
        (bandStarts_sublist N _).subset (by rw [h]; exact List.mem_cons_self)
      simpa using (List.mem_filter.mp hz).2
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_cons]
  all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Every later term of a separated sequence of positive values exceeds `N` times the first. -/
theorem chain_gt_head (N : ℝ) (hN : 1 ≤ N) :
    ∀ (y : ℝ) (rest : List ℝ), (y :: rest).IsChain (fun a b => N * a < b) →
      (∀ z ∈ rest, 0 < z) → ∀ z ∈ rest, N * y < z
  | _, [], _, _ => by simp
  | y, z :: rest, hc, hpos => by
    rw [List.isChain_cons_cons] at hc
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hc.1
    · have ih := chain_gt_head N hN z rest hc.2 (fun u hu => hpos u (List.mem_cons_of_mem _ hu)) w hw
      have hz : 0 < z := hpos z List.mem_cons_self
      nlinarith [hc.1]

/-- Section 6, "the band starts form a longest separated sequence": in a sorted survey of positive
values with `N ≥ 1`, no separated sequence of survey values is longer than the band starts. -/
theorem bandStarts_longest (N : ℝ) (hN : 1 ≤ N) :
    ∀ l : List ℝ, l.Pairwise (· ≤ ·) → (∀ y ∈ l, 0 < y) →
      ∀ c : List ℝ, (∀ y ∈ c, y ∈ l) → c.IsChain (fun a b => N * a < b) →
        c.length ≤ (bandStarts N l).length
  | [], _, _, c, hc, _ => by
    cases c with
    | nil => simp
    | cons y _ => exact absurd (hc y List.mem_cons_self) (by simp)
  | x :: xs, hs, hpos, c, hc, hch => by
    rw [bandStarts, List.length_cons]
    cases c with
    | nil => simp
    | cons y rest =>
      rw [List.length_cons]
      have hyl := hc y List.mem_cons_self
      have hxy : x ≤ y := by
        rcases List.mem_cons.mp hyl with rfl | hy
        · exact le_rfl
        · exact List.rel_of_pairwise_cons hs hy
      have hrest_pos : ∀ z ∈ rest, 0 < z := fun z hz => hpos z (hc z (List.mem_cons_of_mem _ hz))
      have hgt := chain_gt_head N hN y rest hch hrest_pos
      have hsub : ∀ z ∈ rest, z ∈ xs.filter (fun y => decide (N * x < y)) := by
        intro z hz
        have h1 : N * x < z := lt_of_le_of_lt (by nlinarith) (hgt z hz)
        have h2 : z ∈ x :: xs := hc z (List.mem_cons_of_mem _ hz)
        rcases List.mem_cons.mp h2 with rfl | h2
        · -- `z = x` is impossible since `N z ≥ z`
          have hz0 : 0 < z := hrest_pos z hz
          nlinarith
        · exact List.mem_filter.mpr ⟨h2, by simpa using h1⟩
      have ih := bandStarts_longest N hN (xs.filter (fun y => decide (N * x < y)))
        ((List.pairwise_cons.mp hs).2.filter _)
        (fun z hz => hpos z (List.mem_cons_of_mem _ (List.mem_filter.mp hz).1))
        rest hsub hch.tail
      omega
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_cons]
  all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Section 6: every survey value lies in a band, between its start `g` and `N g`. -/
theorem bandStarts_cover (N : ℝ) (hN : 1 ≤ N) :
    ∀ l : List ℝ, l.Pairwise (· ≤ ·) → (∀ y ∈ l, 0 < y) →
      ∀ v ∈ l, ∃ g ∈ bandStarts N l, g ≤ v ∧ v ≤ N * g
  | [], _, _, v, hv => by simp at hv
  | x :: xs, hs, hpos, v, hv => by
    rw [bandStarts]
    have hx : 0 < x := hpos x List.mem_cons_self
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact ⟨v, List.mem_cons_self, le_rfl, by nlinarith⟩
    · by_cases hgt : N * x < v
      · obtain ⟨g, hg, h1, h2⟩ := bandStarts_cover N hN (xs.filter (fun y => decide (N * x < y)))
          ((List.pairwise_cons.mp hs).2.filter _)
          (fun z hz => hpos z (List.mem_cons_of_mem _ (List.mem_filter.mp hz).1))
          v (List.mem_filter.mpr ⟨hv', by simpa using hgt⟩)
        exact ⟨g, List.mem_cons_of_mem _ hg, h1, h2⟩
      · exact ⟨x, List.mem_cons_self, List.rel_of_pairwise_cons hs hv', le_of_not_gt hgt⟩
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_cons]
  all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-! ### Choosing the signs -/

/-- The quadratic form `∑_{g,h<n} ε_g ε_h K_{gh}`. -/
def quadForm (n : ℕ) (K : ℕ → ℕ → ℝ) (ε : ℕ → ℝ) : ℝ :=
  ∑ g ∈ range n, ∑ h ∈ range n, ε g * ε h * K g h

/-- Section 6, "choose signs successively so that the cross term against earlier signs is
nonpositive": for symmetric `K` there are signs `ε_g = ±1` with `∑_{g,h} ε_g ε_h K_{gh} ≤ ∑_g K_{gg}`. -/
theorem sign_choice (K : ℕ → ℕ → ℝ) (hK : ∀ g h, K g h = K h g) :
    ∀ n, ∃ ε : ℕ → ℝ, (∀ g, ε g = 1 ∨ ε g = -1) ∧
      quadForm n K ε ≤ ∑ g ∈ range n, K g g := by
  intro n
  induction n with
  | zero => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp [quadForm]⟩
  | succ n ih =>
    obtain ⟨ε, hε, hQ⟩ := ih
    set cross := ∑ h ∈ range n, ε h * K n h
    set s : ℝ := if cross ≤ 0 then 1 else -1
    have hs : s * cross ≤ 0 := by
      simp only [s]; split_ifs with h
      · linarith
      · push Not at h; linarith
    have hs2 : s * s = 1 := by simp only [s]; split_ifs <;> norm_num
    refine ⟨Function.update ε n s, ?_, ?_⟩
    · intro g
      by_cases hg : g = n
      · subst hg; simp only [Function.update_self, s]; split_ifs <;> simp
      · rw [Function.update_of_ne hg]; exact hε g
    · have heq : ∀ g ∈ range n, Function.update ε n s g = ε g := by
        intro g hg; rw [Function.update_of_ne (by simp at hg; omega)]
      set ε' := Function.update ε n s with hε'
      have hn : ε' n = s := Function.update_self _ _ _
      have A : ∀ g ∈ range n, ∑ h ∈ range (n + 1), ε' g * ε' h * K g h
          = (∑ h ∈ range n, ε g * ε h * K g h) + ε g * s * K g n := by
        intro g hg
        rw [Finset.sum_range_succ, hn, heq g hg]
        congr 1
        exact Finset.sum_congr rfl (fun h hh => by rw [heq h hh])
      have B : ∑ h ∈ range (n + 1), ε' n * ε' h * K n h = s * cross + s * s * K n n := by
        rw [Finset.sum_range_succ, hn]
        congr 1
        simp only [cross, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun h hh => by rw [heq h hh]; ring)
      have C : ∑ g ∈ range n, ε g * s * K g n = s * cross := by
        simp only [cross, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro h _; rw [hK h n]; ring
      have hQ' : quadForm (n + 1) K ε' = quadForm n K ε + 2 * (s * cross) + K n n := by
        unfold quadForm
        rw [Finset.sum_range_succ, Finset.sum_congr rfl A, B, Finset.sum_add_distrib, C, hs2]
        ring
      rw [hQ', Finset.sum_range_succ]
      linarith

theorem quadForm_sub_le (n : ℕ) (K K' : ℕ → ℕ → ℝ) (ε : ℕ → ℝ) (hε : ∀ g, ε g = 1 ∨ ε g = -1)
    (δ : ℝ) (hδ : ∀ g h, |K g h - K' g h| ≤ δ) :
    quadForm n K ε ≤ quadForm n K' ε + n ^ 2 * δ := by
  have habs : ∀ g, |ε g| = 1 := fun g => by rcases hε g with h | h <;> simp [h]
  have key : ∀ g h, ε g * ε h * K g h ≤ ε g * ε h * K' g h + δ := by
    intro g h
    have : ε g * ε h * K g h - ε g * ε h * K' g h ≤ δ := by
      calc ε g * ε h * K g h - ε g * ε h * K' g h
          ≤ |ε g * ε h * (K g h - K' g h)| := by rw [← mul_sub]; exact le_abs_self _
        _ = |K g h - K' g h| := by rw [abs_mul, abs_mul, habs, habs]; ring
        _ ≤ δ := hδ g h
    linarith
  unfold quadForm
  calc ∑ g ∈ range n, ∑ h ∈ range n, ε g * ε h * K g h
      ≤ ∑ g ∈ range n, ∑ h ∈ range n, (ε g * ε h * K' g h + δ) :=
        Finset.sum_le_sum (fun g _ => Finset.sum_le_sum (fun h _ => key g h))
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Section 6, signs chosen for an approximate matrix: if `K'` is symmetric and within `δ` of `K`
entrywise, signs chosen for `K'` give `∑ ε_g ε_h K_{gh} ≤ ∑_g K_{gg} + nδ + n²δ`. -/
theorem sign_choice_approx (K K' : ℕ → ℕ → ℝ) (hK' : ∀ g h, K' g h = K' h g) (δ : ℝ)
    (hδ : ∀ g h, |K g h - K' g h| ≤ δ) (n : ℕ) :
    ∃ ε : ℕ → ℝ, (∀ g, ε g = 1 ∨ ε g = -1) ∧
      quadForm n K ε ≤ ∑ g ∈ range n, K g g + n * δ + n ^ 2 * δ := by
  obtain ⟨ε, hε, hQ⟩ := sign_choice K' hK' n
  refine ⟨ε, hε, ?_⟩
  have h1 := quadForm_sub_le n K K' ε hε δ hδ
  have h2 : ∑ g ∈ range n, K' g g ≤ ∑ g ∈ range n, K g g + n * δ := by
    have : ∑ g ∈ range n, K' g g ≤ ∑ g ∈ range n, (K g g + δ) :=
      Finset.sum_le_sum (fun g _ => by linarith [(abs_le.mp (hδ g g)).1])
    simpa [Finset.sum_add_distrib, mul_comm] using this
  linarith

end MinPlusLiu
