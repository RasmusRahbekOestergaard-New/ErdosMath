/-
Corollary 10.1 (Shortest paths): the correctness of repeated min-plus squaring.

«Add zero loops. … Replace each missing edge by `8nW`. Repeatedly square until the covered length is
the first power of two at least `n`. A walk of this length uses fewer than `2n` edges, so one
replacement makes its weight larger than `nW`. A finite shortest path has a simple representative
of at most `n − 1` edges. Thus a value above `nW` identifies an unreachable pair.»

* `sqPow_spec`: after `s` squarings of a matrix with nonpositive diagonal, entry `(i, j)` is the
  least weight of a walk from `i` to `j` with at most `2^s` steps.
* `exists_short_walk`: without negative cycles every walk can be shortened to fewer than `n` steps
  without increasing its weight, keeping its edges inside any prescribed edge set.
* `apsp_by_squaring`: the corollary's reduction, with the replacement weight `8nW`.
-/
import MinPlusLiu.Basic

namespace MinPlusLiu

open Finset

variable {n : ℕ}

/-- Weight of the walk `f 0, f 1, …, f L`. -/
def wt (w : Fin n → Fin n → ℤ) (f : ℕ → Fin n) (L : ℕ) : ℤ :=
  ∑ l ∈ range L, w (f l) (f (l + 1))

/-- `s` successive min-plus squarings. -/
def sqPow [NeZero n] (w : Fin n → Fin n → ℤ) : ℕ → Fin n → Fin n → ℤ
  | 0 => w
  | s + 1 => minPlus (sqPow w s) (sqPow w s)

theorem wt_split (w : Fin n → Fin n → ℤ) (f : ℕ → Fin n) (a b : ℕ) :
    wt w f (a + b) = wt w f a + wt w (fun l => f (a + l)) b := by
  unfold wt
  rw [sum_range_add]
  simp only [add_assoc]

theorem wt_congr (w : Fin n → Fin n → ℤ) (f g : ℕ → Fin n) (L : ℕ) (h : ∀ l ≤ L, f l = g l) :
    wt w f L = wt w g L := by
  unfold wt
  exact sum_congr rfl fun l hl => by
    have := mem_range.1 hl
    rw [h l (by omega), h (l + 1) (by omega)]

/-- Concatenation of a walk of length `L₁` with one starting where it ends. -/
def concat (f₁ f₂ : ℕ → Fin n) (L₁ : ℕ) : ℕ → Fin n :=
  fun l => if l ≤ L₁ then f₁ l else f₂ (l - L₁)

theorem wt_concat (w : Fin n → Fin n → ℤ) (f₁ f₂ : ℕ → Fin n) (L₁ L₂ : ℕ) (h : f₁ L₁ = f₂ 0) :
    wt w (concat f₁ f₂ L₁) (L₁ + L₂) = wt w f₁ L₁ + wt w f₂ L₂ := by
  rw [wt_split]
  congr 1
  · exact wt_congr _ _ _ _ fun l hl => by simp [concat, hl]
  · refine wt_congr _ _ _ _ fun l hl => ?_
    rcases l with _ | l
    · simp [concat, h]
    · simp [concat]

/-- Repeated squaring: entry `(i, j)` of `sqPow w s` is the least weight of a walk from `i` to `j`
with at most `2^s` steps, provided `wᵢᵢ ≤ 0` («add zero loops»). -/
theorem sqPow_spec [NeZero n] (w : Fin n → Fin n → ℤ) (hdiag : ∀ i, w i i ≤ 0) (s : ℕ) :
    ∀ i j : Fin n, (∀ L ≤ 2 ^ s, ∀ f : ℕ → Fin n, f 0 = i → f L = j → sqPow w s i j ≤ wt w f L) ∧
      ∃ L ≤ 2 ^ s, ∃ f : ℕ → Fin n, f 0 = i ∧ f L = j ∧ wt w f L = sqPow w s i j := by
  induction s with
  | zero =>
    intro i j
    refine ⟨fun L hL f h0 hL' => ?_, 1, by simp, fun l => if l = 0 then i else j, by simp, by simp,
      by simp [wt, sqPow]⟩
    simp only [pow_zero] at hL
    interval_cases L
    · subst h0; rw [← hL']; simp [wt, sqPow, hdiag]
    · simp [wt, sqPow, h0, hL']
  | succ s ih =>
    intro i j
    constructor
    · intro L hL f h0 hL'
      -- split at `m = min L 2^s`
      set m := min L (2 ^ s)
      have hm : m ≤ L := min_le_left _ _
      have hm2 : m = L ∨ m = 2 ^ s := by
        rcases min_choice L (2 ^ s) with h | h <;> simp [m, h]
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm
      rw [hr] at hL' ⊢
      rw [wt_split]
      have h1 := (ih i (f m)).1 m (min_le_right _ _) f h0 rfl
      have h2 := (ih (f m) j).1 r (by rw [pow_succ] at hL; omega) (fun l => f (m + l))
        (by simp) (by simpa using hL')
      calc sqPow w (s + 1) i j ≤ sqPow w s i (f m) + sqPow w s (f m) j := minPlus_le _ _ _ _ _
        _ ≤ _ := add_le_add h1 h2
    · obtain ⟨k, hk⟩ := exists_isWitness (sqPow w s) (sqPow w s) i j
      obtain ⟨L₁, hL₁, f₁, h10, h1L, h1w⟩ := (ih i k).2
      obtain ⟨L₂, hL₂, f₂, h20, h2L, h2w⟩ := (ih k j).2
      refine ⟨L₁ + L₂, by rw [pow_succ]; omega, concat f₁ f₂ L₁, by simp [concat, h10], ?_, ?_⟩
      · rcases L₂ with _ | L₂
        · simp [concat, h1L, ← h2L, h20]
        · simp [concat]; rw [← h2L]
      · rw [wt_concat _ _ _ _ _ (h1L.trans h20.symm), h1w, h2w]
        exact hk

/-- Walks all of whose steps lie in the edge set `P`. -/
def IsWalkIn (P : Fin n → Fin n → Prop) (f : ℕ → Fin n) (L : ℕ) : Prop :=
  ∀ l < L, P (f l) (f (l + 1))

/-- «A finite shortest path has a simple representative of at most `n − 1` edges»: without
negative cycles in `P`, every walk in `P` can be replaced by one with fewer than `n` steps, the
same ends and no larger weight. -/
theorem exists_short_walk (w : Fin n → Fin n → ℤ) (P : Fin n → Fin n → Prop)
    (hcyc : ∀ L f, IsWalkIn P f L → f 0 = f L → 0 ≤ wt w f L) :
    ∀ L (f : ℕ → Fin n), IsWalkIn P f L →
      ∃ L' < n, ∃ g : ℕ → Fin n, IsWalkIn P g L' ∧ g 0 = f 0 ∧ g L' = f L ∧ wt w g L' ≤ wt w f L := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro f hf
  by_cases hL : L < n
  · exact ⟨L, hL, f, hf, rfl, rfl, le_rfl⟩
  push Not at hL
  -- pigeonhole on the `L + 1` visited vertices
  obtain ⟨x, y, hxy, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun l : Fin (L + 1) => f l) (by simp; omega)
  -- order the repetition as `a < b`
  obtain ⟨a, b, hab, hbL, hfab⟩ : ∃ a b, a < b ∧ b ≤ L ∧ f a = f b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
    · exact ⟨x, y, h, by omega, hfxy⟩
    · exact ⟨y, x, h, by omega, hfxy.symm⟩
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hab
  obtain rfl : b = a + (c + 1) := by omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hbL
  -- the walk is prefix (a) + cycle (c + 1) + suffix (d)
  set g : ℕ → Fin n := fun l => if l ≤ a then f l else f (l + (c + 1))
  have hsplitf : wt w f (a + (c + 1) + d) =
      wt w f a + wt w (fun l => f (a + l)) (c + 1) + wt w (fun l => f (a + (c + 1) + l)) d := by
    rw [wt_split, wt_split]
  have hsplitg : wt w g (a + d) = wt w f a + wt w (fun l => f (a + (c + 1) + l)) d := by
    rw [wt_split]
    congr 1
    · exact wt_congr _ _ _ _ fun l hl => by simp [g, hl]
    · refine wt_congr _ _ _ _ fun l _ => ?_
      rcases l with _ | l
      · simp [g, hfab]
      · simp only [g]; rw [if_neg (by omega)]; congr 1; omega
  have hcycle : 0 ≤ wt w (fun l => f (a + l)) (c + 1) := by
    refine hcyc _ _ (fun l hl => ?_) (by simpa using hfab)
    have := hf (a + l) (by omega); simpa [add_assoc] using this
  have hgw : IsWalkIn P g (a + d) := by
    intro l hl
    by_cases hla : l < a
    · have := hf l (by omega)
      simp only [g]; rw [if_pos hla.le, if_pos (by omega)]; exact this
    · have := hf (l + (c + 1)) (by omega)
      simp only [g]
      rcases (not_lt.1 hla).lt_or_eq with h | h
      · rw [if_neg (by omega), if_neg (by omega), show l + 1 + (c + 1) = l + (c + 1) + 1 by omega]
        exact this
      · subst h
        rw [if_pos le_rfl, if_neg (by omega), hfab, show a + 1 + (c + 1) = a + (c + 1) + 1 by omega]
        exact this
  obtain ⟨L', hL', g', hg'w, hg'0, hg'L, hg'wt⟩ := ih (a + d) (by omega) g hgw
  refine ⟨L', hL', g', hg'w, ?_, ?_, ?_⟩
  · rw [hg'0]; simp [g]
  · rw [hg'L]; simp only [g]
    rcases d with _ | d
    · simp [hfab]
    · rw [if_neg (by omega)]; congr 1; omega
  · linarith

/-- Corollary 10.1, the reduction. `w` is a matrix with missing edges replaced and zero loops
added; `P` marks the genuine edges and the loops. Every genuine weight is in `[−W, W]`, every
replaced weight is `8nW`, loops are nonpositive, `W ≥ 1` and there is no negative cycle of genuine
edges. After `s` squarings with `n ≤ 2^s < 2n`:
* a value at most `nW` means a genuine walk exists, and conversely;
* in that case the value is the least weight of a genuine walk. -/
theorem apsp_by_squaring [NeZero n] (w : Fin n → Fin n → ℤ) (P : Fin n → Fin n → Prop)
    (W : ℤ) (hW : 1 ≤ W) (hdiag : ∀ i, w i i ≤ 0)
    (hgen : ∀ i j, P i j → -W ≤ w i j ∧ w i j ≤ W) (hrep : ∀ i j, ¬ P i j → w i j = 8 * n * W)
    (hcyc : ∀ L f, IsWalkIn P f L → f 0 = f L → 0 ≤ wt w f L)
    (s : ℕ) (hs1 : n ≤ 2 ^ s) (hs2 : 2 ^ s < 2 * n) (i j : Fin n) :
    (sqPow w s i j ≤ n * W ↔ ∃ L f, IsWalkIn P f L ∧ f 0 = i ∧ f L = j) ∧
      (∀ L f, IsWalkIn P f L → f 0 = i → f L = j → sqPow w s i j ≤ wt w f L) ∧
      (sqPow w s i j ≤ n * W → ∃ L f, IsWalkIn P f L ∧ f 0 = i ∧ f L = j ∧ wt w f L = sqPow w s i j) := by
  have hspec := sqPow_spec w hdiag s
  -- every edge weight is at least `−W`
  have hlow : ∀ a b, -W ≤ w a b := by
    intro a b
    by_cases h : P a b
    · exact (hgen a b h).1
    · rw [hrep a b h]; have : (0 : ℤ) ≤ n := by positivity
      nlinarith
  -- a walk of at most `2^s < 2n` steps through a replaced edge weighs more than `nW`
  have hheavy : ∀ L f, L ≤ 2 ^ s → ¬ IsWalkIn P f L → (n : ℤ) * W < wt w f L := by
    intro L f hL hnot
    simp only [IsWalkIn, not_forall] at hnot
    obtain ⟨l, hl, hP⟩ := hnot
    unfold wt
    rw [← sum_erase_add _ _ (mem_range.2 hl), hrep _ _ hP]
    have hrest : -(W * ((range L).erase l).card) ≤
        ∑ x ∈ (range L).erase l, w (f x) (f (x + 1)) := by
      rw [neg_le, ← sum_neg_distrib, mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x _ => by linarith [hlow (f x) (f (x + 1))]
    have hcard : (((range L).erase l).card : ℤ) ≤ 2 * n := by
      rw [card_erase_of_mem (mem_range.2 hl), card_range]
      have : L - 1 ≤ 2 * n := by omega
      exact_mod_cast this
    have : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_neZero n
    nlinarith
  -- every genuine walk has a genuine representative with fewer than `n` steps
  have hshort := exists_short_walk w P hcyc
  have hlower : ∀ L f, IsWalkIn P f L → f 0 = i → f L = j → sqPow w s i j ≤ wt w f L := by
    intro L f hf h0 hL
    obtain ⟨L', hL', g, -, hg0, hgL, hgw⟩ := hshort L f hf
    exact ((hspec i j).1 L' (by omega) g (hg0.trans h0) (hgL.trans hL)).trans hgw
  obtain ⟨L₀, hL₀, f₀, hf₀0, hf₀L, hf₀w⟩ := (hspec i j).2
  have hattain : sqPow w s i j ≤ n * W → IsWalkIn P f₀ L₀ := by
    intro hle
    by_contra hnot
    have := hheavy L₀ f₀ hL₀ hnot
    omega
  refine ⟨⟨fun hle => ⟨L₀, f₀, hattain hle, hf₀0, hf₀L⟩, ?_⟩, hlower,
    fun hle => ⟨L₀, f₀, hattain hle, hf₀0, hf₀L, hf₀w⟩⟩
  rintro ⟨L, f, hf, h0, hL⟩
  obtain ⟨L', hL', g, hgP, hg0, hgL, -⟩ := hshort L f hf
  have h1 := (hspec i j).1 L' (by omega) g (hg0.trans h0) (hgL.trans hL)
  -- a genuine walk of fewer than `n` steps weighs at most `(n − 1) W`
  have h2 : wt w g L' ≤ n * W := by
    unfold wt
    calc ∑ l ∈ range L', w (g l) (g (l + 1)) ≤ ∑ _l ∈ range L', W :=
          sum_le_sum fun l hl => (hgen _ _ (hgP l (mem_range.1 hl))).2
      _ = L' * W := by simp
      _ ≤ n * W := by
          have : (L' : ℤ) ≤ n := by exact_mod_cast hL'.le
          nlinarith
  exact h1.trans h2

end MinPlusLiu
