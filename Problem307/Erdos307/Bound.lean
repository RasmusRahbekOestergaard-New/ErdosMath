import Erdos307.Basic

/-!
# Erdős Problem 307: `|P ∪ Q| ≥ 60`

The usual argument gives `∑_{P ∪ Q} 1/p > 2` (`square_test`), but this only yields
`|P ∪ Q| ≥ 59`: the reciprocals of the first 59 primes already sum to `2.00235…`.
To rule out 59 elements we use the square test: with `S = P ∪ Q`, `M = ∏ S`, `N = num S`,
both `N + 2M` and `N - 2M` must be perfect squares.

`check` is a depth-first search over the primes below 797 that proves: every set `S` of at
most 59 primes has `N ≤ 2M`, or fails the square test. (A prime `≥ 797` cannot occur: the 58
smallest primes sum to `1.99874…` and `1/797 < 0.00126`.) `check_sound` proves the search is
sound; the search itself (about 3·10⁷ nodes) is run by `native_decide`.
-/

namespace Erdos307

open Finset

/-- Bound on the primes that can occur in a set of at most 59 primes with `∑ 1/p > 2`. -/
def B : ℕ := 797

def isSq (n : ℕ) : Bool := Nat.sqrt n * Nat.sqrt n == n

lemma isSq_of_isSquare {n : ℕ} (h : IsSquare n) : isSq n = true := by
  obtain ⟨r, rfl⟩ := h
  simp [isSq, Nat.sqrt_eq]

/-- The leaf test: sum `N / M ≤ 2`, or one of `N ± 2M` is not a square. -/
def good (M N : ℕ) : Bool :=
  decide (N ≤ 2 * M) || !(isSq (N + 2 * M) && isSq (N - 2 * M))

/-- `check L k M N`: every way of adding at most `k` further elements, each in `L` or `≥ B`,
to a set with reciprocal sum `N / M`, gives a set passing `good`. -/
def check : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], 0, M, N => good M N
  | [], k + 1, M, N => decide (N * B + M * (k + 1) ≤ 2 * M * B)
  | _ :: _, 0, M, N => good M N
  | p :: L, k + 1, M, N =>
      decide (N * p + M * (k + 1) ≤ 2 * M * p) ||
        (check L k (M * p) (N * p + M) && check L (k + 1) M N)

/-- Pruning: if all new elements are `≥ p` and there are at most `k` of them, the reciprocal sum
stays `≤ N/M + k/p`. -/
lemma prune {M N p k : ℕ} (hM : 0 < M) (hp : 0 < p) (h : N * p + M * k ≤ 2 * M * p)
    (S : Finset ℕ) (hS : ∀ s ∈ S, p ≤ s) (hk : S.card ≤ k) :
    good (M * ∏ s ∈ S, s) (N * ∏ s ∈ S, s + M * num S) = true := by
  have hS0 : ∀ s ∈ S, s ≠ 0 := fun s hs => (lt_of_lt_of_le hp (hS s hs)).ne'
  have hX : (0 : ℚ) < ∏ s ∈ S, (s : ℚ) := prod_pos fun s hs => by
    exact_mod_cast Nat.pos_of_ne_zero (hS0 s hs)
  have hsum : ∑ s ∈ S, (1 : ℚ) / s ≤ k / p := by
    calc ∑ s ∈ S, (1 : ℚ) / s ≤ ∑ _s ∈ S, (1 : ℚ) / p := by
          refine sum_le_sum fun s hs => ?_
          apply one_div_le_one_div_of_le (by exact_mod_cast hp)
          exact_mod_cast hS s hs
      _ = S.card / p := by simp [div_eq_mul_inv]
      _ ≤ k / p := by gcongr
  have key : (N : ℚ) + M * (k / p) ≤ 2 * M := by
    have hp' : (0 : ℚ) < p := by exact_mod_cast hp
    have h' : (N : ℚ) * p + M * k ≤ 2 * M * p := by exact_mod_cast h
    rw [mul_div_assoc', add_div' _ _ _ hp'.ne', div_le_iff₀ hp']
    linarith
  have : ((N * ∏ s ∈ S, s + M * num S : ℕ) : ℚ) ≤ ((2 * (M * ∏ s ∈ S, s) : ℕ) : ℚ) := by
    push_cast
    rw [num_cast hS0]
    have hM' : (0 : ℚ) ≤ M := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsum hM']
  simp only [good, Bool.or_eq_true, decide_eq_true_eq]
  left
  exact_mod_cast this

theorem check_sound (L : List ℕ) (hL : L.Pairwise (· < ·)) (hb : ∀ x ∈ L, 0 < x ∧ x < B) :
    ∀ (k M N : ℕ), 0 < M → check L k M N = true → ∀ S : Finset ℕ,
      (∀ s ∈ S, s ∈ L ∨ B ≤ s) → S.card ≤ k →
      good (M * ∏ s ∈ S, s) (N * ∏ s ∈ S, s + M * num S) = true := by
  induction L with
  | nil =>
    intro k M N hM hc S hS hk
    cases k with
    | zero =>
      rw [Nat.le_zero, card_eq_zero] at hk
      subst hk
      simpa [check] using hc
    | succ k =>
      simp only [check, decide_eq_true_eq] at hc
      exact prune hM (by decide) hc S (fun s hs => by simpa using hS s hs) hk
  | cons p L ih =>
    intro k M N hM hc S hS hk
    have hL' : L.Pairwise (· < ·) := (List.pairwise_cons.1 hL).2
    have hpL : ∀ x ∈ L, p < x := (List.pairwise_cons.1 hL).1
    have hp := hb p (List.mem_cons_self ..)
    have hb' : ∀ x ∈ L, 0 < x ∧ x < B := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    cases k with
    | zero =>
      rw [Nat.le_zero, card_eq_zero] at hk
      subst hk
      simpa [check] using hc
    | succ k =>
      simp only [check, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with hc | ⟨hc1, hc2⟩
      · refine prune hM hp.1 hc S (fun s hs => ?_) hk
        rcases hS s hs with h | h
        · rcases List.mem_cons.1 h with rfl | h
          · exact le_rfl
          · exact (hpL s h).le
        · exact (hp.2.trans_le h).le
      · by_cases hpS : p ∈ S
        · -- `p` is taken
          set S' := S.erase p
          have hSe : S = insert p S' := (insert_erase hpS).symm
          have hpS' : p ∉ S' := notMem_erase p S
          have hS' : ∀ s ∈ S', s ∈ L ∨ B ≤ s := fun s hs => by
            rcases hS s (mem_of_mem_erase hs) with h | h
            · rcases List.mem_cons.1 h with h | h
              · exact absurd h (ne_of_mem_erase hs)
              · exact Or.inl h
            · exact Or.inr h
          have hk' : S'.card ≤ k := by
            show (S.erase p).card ≤ k
            rw [card_erase_of_mem hpS]
            omega
          have := ih hL' hb' k (M * p) (N * p + M) (Nat.mul_pos hM hp.1) hc1 S' hS' hk'
          rw [hSe, prod_insert hpS', num_insert hpS']
          convert this using 2 <;> ring
        · -- `p` is skipped
          refine ih hL' hb' (k + 1) M N hM hc2 S (fun s hs => ?_) hk
          rcases hS s hs with h | h
          · rcases List.mem_cons.1 h with rfl | h
            · exact absurd hs hpS
            · exact Or.inl h
          · exact Or.inr h

/-- The primes below `B`, in increasing order. -/
def primesBelow : List ℕ := (List.range B).filter Nat.Prime

lemma primesBelow_pairwise : primesBelow.Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

lemma primesBelow_bound : ∀ x ∈ primesBelow, 0 < x ∧ x < B := fun x hx => by
  simp only [primesBelow, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
  exact ⟨hx.2.pos, hx.1⟩

/-- The computation: every set of at most 59 primes has reciprocal sum `≤ 2`
or fails the square test. -/
theorem check_59 : check primesBelow 59 1 0 = true := by native_decide

/-- **`|P ∪ Q| ≥ 60`** for any solution of Erdős Problem 307 in primes. -/
theorem card_ge_60 {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h : (∑ p ∈ P, (1 : ℚ) / p) * (∑ q ∈ Q, (1 : ℚ) / q) = 1) : 60 ≤ (P ∪ Q).card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨h1, h2, h3⟩ := square_test hP hQ h
  have hS : ∀ s ∈ P ∪ Q, s ∈ primesBelow ∨ B ≤ s := fun s hs => by
    have hs' : s.Prime := by
      rcases mem_union.1 hs with h | h
      · exact hP s h
      · exact hQ s h
    by_cases hsB : s < B
    · left
      simp [primesBelow, hsB, hs']
    · right; omega
  have := check_sound primesBelow primesBelow_pairwise primesBelow_bound 59 1 0 one_pos check_59
    (P ∪ Q) hS (by omega)
  simp only [one_mul, zero_mul, zero_add, good, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.and_eq_false_iff] at this
  rcases this with h | h | h
  · omega
  · rw [isSq_of_isSquare h2] at h; simp at h
  · rw [isSq_of_isSquare h3] at h; simp at h

/-- For any solution, `|P| + |Q| ≥ 60` (the sets are disjoint). -/
theorem card_add_ge_60 {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h : (∑ p ∈ P, (1 : ℚ) / p) * (∑ q ∈ Q, (1 : ℚ) / q) = 1) : 60 ≤ P.card + Q.card := by
  rw [← card_union_of_disjoint (disjoint_of_primes hP hQ h)]
  exact card_ge_60 hP hQ h

end Erdos307
