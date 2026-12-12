import Mathlib

/-!
# Erdős Problem 881: basic facts

Erdős Problem 881 ([erdosproblems.com/881](https://www.erdosproblems.com/881)): let `A ⊆ ℕ` be an
asymptotic basis of order `k` such that `A \ B` is not a basis of order `k` for any infinite
`B ⊆ A`. Must some infinite `B ⊆ A` leave `A \ B` a basis of order `k + 1`?

The problem was settled by others in December 2026 (yes for `k ≤ 2`, no for `k ≥ 3`); see
`note.md`. This file proves the two elementary pieces of that picture:

* `private_target_criterion`: the reduction behind every known negative answer. If every element
  `a` of a `k`-basis `A` has infinitely many *private targets*, integers that are not sums of `k + 1`
  elements of `A \ {a}`, then `A` is a counterexample at order `k`.
* `order_one`: the answer is yes for `k = 1`.

## Conventions

`IsSumOf A k n` says that `n` is a sum of exactly `k` elements of `A`, repetitions allowed.
`IsAsymptoticAddBasisOfOrder A k` says that all but finitely many `n` are such sums. This is the
predicate `Set.IsAsymptoticAddBasisOfOrder` of `google-deepmind/formal-conjectures`
(`∀ᶠ a in cofinite, a ∈ k • A`), written in the equivalent form given there by
`Set.isAsymptoticAddBasisOfOrder_iff_sum`, so that this project only needs Mathlib.
-/

open Filter

namespace Erdos881

/-- `n` is a sum of exactly `k` elements of `A` (repetitions allowed). -/
def IsSumOf (A : Set ℕ) (k n : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i, f i ∈ A) ∧ ∑ i, f i = n

/-- `A` is an asymptotic additive basis of order `k`: all but finitely many natural numbers are
sums of exactly `k` elements of `A`. -/
def IsAsymptoticAddBasisOfOrder (A : Set ℕ) (k : ℕ) : Prop :=
  ∀ᶠ n in cofinite, IsSumOf A k n

/-- The minimality notion of Problem 881, as in `formal-conjectures`. -/
def IsMinimalAsymptoticAddBasisOfOrder (k : ℕ) (A : Set ℕ) : Prop :=
  IsAsymptoticAddBasisOfOrder A k ∧
    ∀ ⦃B : Set ℕ⦄, B ⊆ A → B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \ B) k

/-- The statement of Problem 881, as `erdos_881` in `formal-conjectures` (there it is negated). -/
def Statement : Prop :=
  ∀ (k : ℕ) (A : Set ℕ), IsMinimalAsymptoticAddBasisOfOrder k A →
    ∃ (B : Set ℕ), B ⊆ A ∧ B.Infinite ∧ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1)

/-! ### Elementary lemmas -/

lemma IsSumOf.mono {A A' : Set ℕ} {k n : ℕ} (h : A ⊆ A') (hn : IsSumOf A k n) :
    IsSumOf A' k n := by
  obtain ⟨f, hf, rfl⟩ := hn
  exact ⟨f, fun i => h (hf i), rfl⟩

lemma IsAsymptoticAddBasisOfOrder.mono {A A' : Set ℕ} {k : ℕ} (h : A ⊆ A')
    (hA : IsAsymptoticAddBasisOfOrder A k) : IsAsymptoticAddBasisOfOrder A' k :=
  Filter.Eventually.mono hA fun _ hn => IsSumOf.mono h hn

/-- Adding one more summand from `A`. -/
lemma IsSumOf.add {A : Set ℕ} {k m a : ℕ} (hm : IsSumOf A k m) (ha : a ∈ A) :
    IsSumOf A (k + 1) (m + a) := by
  obtain ⟨f, hf, rfl⟩ := hm
  refine ⟨Fin.snoc f a, fun i => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using ha
    · simpa using hf j
  · simp [Fin.sum_univ_castSucc]

lemma isAsymptoticAddBasisOfOrder_iff {A : Set ℕ} {k : ℕ} :
    IsAsymptoticAddBasisOfOrder A k ↔ ∃ N, ∀ n, N ≤ n → IsSumOf A k n := by
  rw [IsAsymptoticAddBasisOfOrder, Nat.cofinite_eq_atTop, eventually_atTop]

/-- A basis of any order is nonempty. -/
lemma IsAsymptoticAddBasisOfOrder.nonempty {A : Set ℕ} {k : ℕ}
    (hA : IsAsymptoticAddBasisOfOrder A k) : A.Nonempty := by
  obtain ⟨N, hN⟩ := isAsymptoticAddBasisOfOrder_iff.1 hA
  obtain ⟨f, hf, hsum⟩ := hN (N + 1) (by omega)
  cases k with
  | zero => simp at hsum
  | succ k => exact ⟨f 0, hf 0⟩

/-- Padding: a basis of order `k` is a basis of order `k + 1`. -/
lemma IsAsymptoticAddBasisOfOrder.succ {A : Set ℕ} {k : ℕ}
    (hA : IsAsymptoticAddBasisOfOrder A k) : IsAsymptoticAddBasisOfOrder A (k + 1) := by
  obtain ⟨a, ha⟩ := hA.nonempty
  obtain ⟨N, hN⟩ := isAsymptoticAddBasisOfOrder_iff.1 hA
  refine isAsymptoticAddBasisOfOrder_iff.2 ⟨N + a, fun n hn => ?_⟩
  have := (hN (n - a) (by omega)).add ha
  rwa [Nat.sub_add_cancel (by omega)] at this

/-! ### The private-target criterion -/

/-- If `a ∈ B` and infinitely many integers are not sums of `k + 1` elements of `A \ {a}`, then
`A \ B` is not a basis of order `k + 1`. -/
theorem not_basis_of_private {A B : Set ℕ} {k a : ℕ} (ha : a ∈ B)
    (hpriv : {n | ¬ IsSumOf (A \ {a}) (k + 1) n}.Infinite) :
    ¬ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1) := by
  intro hB
  have hsub : A \ B ⊆ A \ {a} := Set.sdiff_subset_sdiff_right (Set.singleton_subset_iff.2 ha)
  have hfin : {n | ¬ IsSumOf (A \ {a}) (k + 1) n}.Finite :=
    eventually_cofinite.1 (Filter.Eventually.mono hB fun _ hn => IsSumOf.mono hsub hn)
  exact hpriv hfin

/-- **Private-target criterion.** Let `A` be a basis of order `k` in which every element `a` has
infinitely many private targets, integers that are not sums of `k + 1` elements of `A \ {a}`.
Then `A` is minimal in the sense of Problem 881, and no infinite deletion leaves a basis of order
`k + 1`. This is the mechanism of the known counterexamples for `k ≥ 3`. -/
theorem private_target_criterion {A : Set ℕ} {k : ℕ} (hA : IsAsymptoticAddBasisOfOrder A k)
    (hpriv : ∀ a ∈ A, {n | ¬ IsSumOf (A \ {a}) (k + 1) n}.Infinite) :
    IsMinimalAsymptoticAddBasisOfOrder k A ∧
      ¬ ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1) := by
  refine ⟨⟨hA, fun B hBA hBinf hB => ?_⟩, ?_⟩
  · obtain ⟨a, ha⟩ := hBinf.nonempty
    exact not_basis_of_private ha (hpriv a (hBA ha)) hB.succ
  · rintro ⟨B, hBA, hBinf, hB⟩
    obtain ⟨a, ha⟩ := hBinf.nonempty
    exact not_basis_of_private ha (hpriv a (hBA ha)) hB

/-- So, to answer Problem 881 negatively, it suffices to build one set with private targets. -/
theorem not_statement_of_private_targets
    (h : ∃ (k : ℕ) (A : Set ℕ), IsAsymptoticAddBasisOfOrder A k ∧
      ∀ a ∈ A, {n | ¬ IsSumOf (A \ {a}) (k + 1) n}.Infinite) :
    ¬ Statement := by
  obtain ⟨k, A, hA, hpriv⟩ := h
  intro hS
  obtain ⟨hmin, hno⟩ := private_target_criterion hA hpriv
  exact hno (hS k A hmin)

/-! ### The case `k = 1` -/

/-- **The answer is yes for `k = 1`**, even without minimality. A basis of order `1` contains every
`n ≥ N`; delete the multiples of `4` above `N`. Every large `n` is `x + y` with `x ∈ {M, M + 1}`,
`M = 4N + 1`, and `y = n - x` chosen not divisible by `4`. -/
theorem order_one (A : Set ℕ) (hA : IsAsymptoticAddBasisOfOrder A 1) :
    ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧ IsAsymptoticAddBasisOfOrder (A \ B) 2 := by
  obtain ⟨N, hN⟩ := isAsymptoticAddBasisOfOrder_iff.1 hA
  have memA : ∀ n, N ≤ n → n ∈ A := by
    intro n hn
    obtain ⟨f, hf, hsum⟩ := hN n hn
    simpa [← hsum] using hf 0
  refine ⟨{n | N ≤ n ∧ n % 4 = 0}, fun n hn => memA n hn.1, ?_, ?_⟩
  · refine Set.infinite_of_forall_exists_gt fun a => ⟨4 * (a + N + 1), ⟨by omega, by omega⟩, ?_⟩
    omega
  · refine isAsymptoticAddBasisOfOrder_iff.2 ⟨6 * N + 4, fun n hn => ?_⟩
    have good : ∀ x, N ≤ x → x % 4 ≠ 0 → x ∈ A \ {n | N ≤ n ∧ n % 4 = 0} :=
      fun x hx h4 => ⟨memA x hx, fun h => h4 h.2⟩
    have pair : ∀ x y, x + y = n → x ∈ A \ {n | N ≤ n ∧ n % 4 = 0} →
        y ∈ A \ {n | N ≤ n ∧ n % 4 = 0} → IsSumOf (A \ {n | N ≤ n ∧ n % 4 = 0}) 2 n := by
      intro x y hxy hx hy
      refine ⟨![x, y], fun i => ?_, by simpa using hxy⟩
      fin_cases i
      · exact hx
      · exact hy
    by_cases h : (n - (4 * N + 1)) % 4 = 0
    · exact pair (4 * N + 2) (n - (4 * N + 2)) (by omega) (good _ (by omega) (by omega))
        (good _ (by omega) (by omega))
    · exact pair (4 * N + 1) (n - (4 * N + 1)) (by omega) (good _ (by omega) (by omega))
        (good _ (by omega) h)

end Erdos881
