import Mathlib

/-!
# Erdős Problem 528: the connective constant of self-avoiding walks

Let `f(n, k)` be the number of self-avoiding walks of `n` steps in `ℤᵏ` starting at the origin.
Erdős asked to determine `C_k = lim_{n → ∞} f(n, k)^{1/n}`.

The problem of *determining* `C_k` is open (no closed form is known or expected; numerically
`C₂ = 2.63815853…`). This file formalises the objects and proves the classical facts:

* `f_submul`: `f(m + n, k) ≤ f(m, k) * f(n, k)` (cut a walk in two);
* `tendsto_connectiveConstant`: the limit `C_k` exists for `k ≥ 1` (Hammersley–Morton, via
  Fekete's subadditive lemma);
* `connectiveConstant_le_root`: `C_k ≤ f(n, k)^{1/n}` for every `n ≥ 1`, so every exact count
  of walks gives a rigorous upper bound;
* `le_connectiveConstant` and `connectiveConstant_le`: `k ≤ C_k ≤ 2k - 1`.

## Encoding

A walk of `n` steps is a sequence `w : Fin n → Step k` of unit steps, where a step is a
coordinate together with a sign. Its position after `j` steps is `pos w j`, the sum of the first
`j` step vectors. The walk is self-avoiding when `j ↦ pos w j` is injective on `{0, …, n}`.
-/

open Finset Filter Topology

namespace Erdos528

/-- A unit step in `ℤᵏ`: a coordinate and a sign (`true` = `+1`). -/
abbrev Step (k : ℕ) := Fin k × Bool

variable {k : ℕ}

/-- The vector `± eᵢ` of a step. -/
def Step.vec (s : Step k) : Fin k → ℤ := Pi.single s.1 (if s.2 then 1 else -1)

/-- The opposite step. -/
def Step.rev (s : Step k) : Step k := (s.1, !s.2)

lemma Step.vec_rev (s : Step k) : s.rev.vec = -s.vec := by
  rcases s with ⟨i, b⟩
  cases b <;> simp [Step.vec, Step.rev, Pi.single_neg]

/-- The `i`-th step vector of a walk, and `0` past its end. -/
def stepVec {n : ℕ} (w : Fin n → Step k) (i : ℕ) : Fin k → ℤ :=
  if h : i < n then (w ⟨i, h⟩).vec else 0

/-- The position of a walk after `j` steps. -/
def pos {n : ℕ} (w : Fin n → Step k) (j : ℕ) : Fin k → ℤ :=
  ∑ i ∈ range j, stepVec w i

/-- A walk is self-avoiding if it never visits the same point twice. -/
def IsSAW {n : ℕ} (w : Fin n → Step k) : Prop :=
  ∀ a, a ≤ n → ∀ b, b ≤ n → pos w a = pos w b → a = b

instance {n : ℕ} : DecidablePred (@IsSAW k n) := fun w => by
  unfold IsSAW; infer_instance

/-- The self-avoiding walks of `n` steps in `ℤᵏ`. -/
def saws (k n : ℕ) : Finset (Fin n → Step k) := univ.filter IsSAW

/-- `f(n, k)`: the number of self-avoiding walks of `n` steps in `ℤᵏ` from the origin. -/
def f (n k : ℕ) : ℕ := (saws k n).card

/-! ### Cutting a walk in two -/

section Cut

variable {m n : ℕ}

/-- The first `m` steps of a walk of `m + n` steps. -/
def left (w : Fin (m + n) → Step k) : Fin m → Step k := fun i => w (Fin.castAdd n i)

/-- The last `n` steps of a walk of `m + n` steps. -/
def right (w : Fin (m + n) → Step k) : Fin n → Step k := fun i => w (Fin.natAdd m i)

lemma stepVec_left (w : Fin (m + n) → Step k) {i : ℕ} (hi : i < m) :
    stepVec (left w) i = stepVec w i := by
  simp [stepVec, left, hi, show i < m + n by omega]

lemma stepVec_right (w : Fin (m + n) → Step k) (i : ℕ) :
    stepVec (right w) i = stepVec w (m + i) := by
  by_cases hi : i < n
  · simp [stepVec, right, hi, show m + i < m + n by omega]
  · simp [stepVec, hi, show ¬ m + i < m + n by omega]

lemma pos_left (w : Fin (m + n) → Step k) {j : ℕ} (hj : j ≤ m) :
    pos (left w) j = pos w j := by
  unfold pos
  refine sum_congr rfl fun i hi => stepVec_left w ?_
  simp at hi; omega

lemma pos_add (w : Fin (m + n) → Step k) (j : ℕ) :
    pos w (m + j) = pos w m + pos (right w) j := by
  unfold pos
  rw [sum_range_add]
  simp [stepVec_right]

lemma left_right_inj {w w' : Fin (m + n) → Step k} (hl : left w = left w')
    (hr : right w = right w') : w = w' := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · exact congrFun hl i
  · exact congrFun hr i

lemma IsSAW.left {w : Fin (m + n) → Step k} (hw : IsSAW w) : IsSAW (left w) := by
  intro a ha b hb hab
  rw [pos_left w ha, pos_left w hb] at hab
  exact hw a (by omega) b (by omega) hab

lemma IsSAW.right {w : Fin (m + n) → Step k} (hw : IsSAW w) : IsSAW (right w) := by
  intro a ha b hb hab
  have := hw (m + a) (by omega) (m + b) (by omega) (by rw [pos_add, pos_add, hab])
  omega

end Cut

/-- **Submultiplicativity.** Cutting a self-avoiding walk of `m + n` steps after `m` steps gives
two self-avoiding walks, and the pair determines the walk. -/
theorem f_submul (m n k : ℕ) : f (m + n) k ≤ f m k * f n k := by
  unfold f
  rw [← card_product]
  refine card_le_card_of_injOn (fun w => (left w, right w)) ?_ ?_
  · intro w hw
    simp only [saws, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw
    simp [saws, hw.left, hw.right]
  · intro w _ w' _ h
    simp only [Prod.mk.injEq] at h
    exact left_right_inj h.1 h.2

/-! ### Lower bound: walks with only positive steps -/

lemma sum_coords_vec_true (i : Fin k) : ∑ x, (Step.vec (i, true)) x = 1 := by
  simp [Step.vec]

lemma sum_coords_pos_of_forall_true {n : ℕ} (w : Fin n → Step k) (hw : ∀ i, (w i).2 = true)
    {j : ℕ} (hj : j ≤ n) : ∑ x, pos w j x = j := by
  induction j with
  | zero => simp [pos]
  | succ j ih =>
    have hjn : j < n := by omega
    rw [pos, sum_range_succ, ← pos]
    simp only [Pi.add_apply, sum_add_distrib, ih (by omega), stepVec, hjn, dif_pos]
    have : w ⟨j, hjn⟩ = ((w ⟨j, hjn⟩).1, true) := Prod.ext rfl (hw _)
    rw [this, sum_coords_vec_true]
    push_cast; ring

lemma isSAW_of_forall_true {n : ℕ} (w : Fin n → Step k) (hw : ∀ i, (w i).2 = true) :
    IsSAW w := by
  intro a ha b hb hab
  have := congrArg (fun v => ∑ x, v x) hab
  simp only [sum_coords_pos_of_forall_true w hw ha, sum_coords_pos_of_forall_true w hw hb] at this
  exact_mod_cast this

/-- Walks that only step in positive directions are self-avoiding, so `kⁿ ≤ f(n, k)`. -/
theorem pow_le_f (n k : ℕ) : k ^ n ≤ f n k := by
  have : (univ : Finset (Fin n → Fin k)).card = k ^ n := by simp
  rw [← this, f]
  refine card_le_card_of_injOn (fun c i => (c i, true)) ?_ ?_
  · intro c _
    simp only [saws, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact isSAW_of_forall_true _ fun _ => rfl
  · intro c _ c' _ h
    funext i
    exact congrArg Prod.fst (congrFun h i)

/-! ### Upper bound: no immediate reversals -/

lemma IsSAW.no_reversal {n : ℕ} {w : Fin (n + 2) → Step k} (hw : IsSAW w) :
    w (Fin.last (n + 1)) ≠ (w ⟨n, by omega⟩).rev := by
  intro h
  have h2 : pos w (n + 2) = pos w n := by
    rw [pos, sum_range_succ, sum_range_succ, ← pos]
    simp only [stepVec, show n < n + 2 by omega, show n + 1 < n + 2 by omega, dif_pos]
    have : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
    rw [this, h, Step.vec_rev]
    abel
  have := hw (n + 2) le_rfl n (by omega) h2
  omega

lemma card_step : Fintype.card (Step k) = 2 * k := by
  simp [Step, mul_comm]

/-- Each self-avoiding walk of `n + 1` steps extends in at most `2k - 1` ways. -/
theorem f_succ_succ_le (n k : ℕ) : f (n + 2) k ≤ (2 * k - 1) * f (n + 1) k := by
  unfold f
  refine card_le_mul_card_image_of_maps_to (f := fun w : Fin ((n + 1) + 1) → Step k => left w)
    ?_ _ ?_
  · intro w hw
    simp only [saws, mem_filter, mem_univ, true_and] at hw ⊢
    exact hw.left
  · intro p _
    set s := (saws k (n + 2)).filter (fun w => left (m := n + 1) (n := 1) w = p)
    have hmaps : ∀ w ∈ s, w (Fin.last (n + 1)) ∈ (univ : Finset (Step k)).erase (p ⟨n, by omega⟩).rev := by
      intro w hw
      simp only [s, saws, mem_filter, mem_univ, true_and] at hw
      refine mem_erase.2 ⟨?_, mem_univ _⟩
      rw [← hw.2]
      exact hw.1.no_reversal
    have hinj : Set.InjOn (fun w : Fin (n + 2) → Step k => w (Fin.last (n + 1))) s := by
      intro w hw w' hw' h
      simp only [s, coe_filter, saws, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw hw'
      refine left_right_inj (m := n + 1) (n := 1) (hw.2.trans hw'.2.symm) ?_
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      exact h
    calc s.card ≤ ((univ : Finset (Step k)).erase (p ⟨n, by omega⟩).rev).card :=
          card_le_card_of_injOn _ hmaps hinj
      _ = 2 * k - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, card_step]

theorem f_one_le (k : ℕ) : f 1 k ≤ 2 * k := by
  calc f 1 k ≤ (univ : Finset (Fin 1 → Step k)).card := card_le_card (filter_subset _ _)
    _ = 2 * k := by simp [mul_comm]

/-- `f(n + 1, k) ≤ 2k (2k - 1)ⁿ`. -/
theorem f_succ_le (n k : ℕ) : f (n + 1) k ≤ 2 * k * (2 * k - 1) ^ n := by
  induction n with
  | zero => simpa using f_one_le k
  | succ n ih =>
    calc f (n + 2) k ≤ (2 * k - 1) * f (n + 1) k := f_succ_succ_le n k
      _ ≤ (2 * k - 1) * (2 * k * (2 * k - 1) ^ n) := Nat.mul_le_mul_left _ ih
      _ = 2 * k * (2 * k - 1) ^ (n + 1) := by ring

/-- A crude form used for the limit: `f(n, k) ≤ 2 (2k - 1)ⁿ` when `k ≥ 1`. -/
theorem f_le_two_mul (n : ℕ) (hk : 1 ≤ k) : f n k ≤ 2 * (2 * k - 1) ^ n := by
  cases n with
  | zero =>
    calc f 0 k ≤ (univ : Finset (Fin 0 → Step k)).card := card_le_card (filter_subset _ _)
      _ ≤ 2 * (2 * k - 1) ^ 0 := by simp
  | succ n =>
    calc f (n + 1) k ≤ 2 * k * (2 * k - 1) ^ n := f_succ_le n k
      _ ≤ 2 * (2 * k - 1) * (2 * k - 1) ^ n := by
          apply Nat.mul_le_mul_right; omega
      _ = 2 * (2 * k - 1) ^ (n + 1) := by ring

/-! ### The limit -/

lemma one_le_f (n : ℕ) (hk : 1 ≤ k) : 1 ≤ f n k :=
  le_trans (one_le_pow₀ hk) (pow_le_f n k)

/-- `log f(n, k)`, a subadditive sequence. -/
noncomputable def u (k : ℕ) (n : ℕ) : ℝ := Real.log (f n k)

lemma u_subadditive (hk : 1 ≤ k) : Subadditive (u k) := by
  intro m n
  have hm : (0 : ℝ) < f m k := by exact_mod_cast one_le_f m hk
  have hn : (0 : ℝ) < f n k := by exact_mod_cast one_le_f n hk
  unfold u
  rw [← Real.log_mul hm.ne' hn.ne']
  apply Real.log_le_log (by exact_mod_cast one_le_f (m + n) hk)
  exact_mod_cast f_submul m n k

lemma u_nonneg (hk : 1 ≤ k) (n : ℕ) : 0 ≤ u k n :=
  Real.log_nonneg (by exact_mod_cast one_le_f n hk)

lemma bddBelow_u (hk : 1 ≤ k) : BddBelow (Set.range fun n : ℕ => u k n / n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (u_nonneg hk n) n.cast_nonneg⟩

lemma root_eq_exp (hk : 1 ≤ k) (n : ℕ) :
    (f n k : ℝ) ^ (1 / (n : ℝ)) = Real.exp (u k n / n) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast one_le_f n hk), u, mul_one_div]

/-- The connective constant `C_k = lim f(n, k)^{1/n}`. -/
noncomputable def connectiveConstant (k : ℕ) : ℝ :=
  limUnder atTop fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))

lemma tendsto_exp_lim (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (Real.exp (u_subadditive hk).lim)) := by
  simp_rw [root_eq_exp hk]
  exact (Real.continuous_exp.tendsto _).comp ((u_subadditive hk).tendsto_lim (bddBelow_u hk))

lemma connectiveConstant_eq (hk : 1 ≤ k) :
    connectiveConstant k = Real.exp (u_subadditive hk).lim :=
  (tendsto_exp_lim hk).limUnder_eq

/-- **Hammersley–Morton.** The limit `C_k = lim_{n → ∞} f(n, k)^{1/n}` exists. -/
theorem tendsto_connectiveConstant (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (connectiveConstant k)) := by
  rw [connectiveConstant_eq hk]
  exact tendsto_exp_lim hk

/-- `C_k` is the infimum of `f(n, k)^{1/n}`: every exact count gives a rigorous upper bound. -/
theorem connectiveConstant_le_root (hk : 1 ≤ k) {n : ℕ} (hn : n ≠ 0) :
    connectiveConstant k ≤ (f n k : ℝ) ^ (1 / (n : ℝ)) := by
  rw [connectiveConstant_eq hk, root_eq_exp hk, Real.exp_le_exp]
  exact (u_subadditive hk).lim_le_div (bddBelow_u hk) hn

/-- The trivial lower bound `k ≤ C_k`. -/
theorem le_connectiveConstant (hk : 1 ≤ k) : (k : ℝ) ≤ connectiveConstant k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [connectiveConstant_eq hk, ← Real.exp_log hk', Real.exp_le_exp]
  refine ge_of_tendsto ((u_subadditive hk).tendsto_lim (bddBelow_u hk)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn', u, mul_comm, ← Real.log_pow]
  apply Real.log_le_log (pow_pos hk' n)
  exact_mod_cast pow_le_f n k

/-- The trivial upper bound `C_k ≤ 2k - 1`. -/
theorem connectiveConstant_le (hk : 1 ≤ k) : connectiveConstant k ≤ 2 * k - 1 := by
  have hb : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k - 1)
  have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [← hcast, connectiveConstant_eq hk, ← Real.exp_log hb, Real.exp_le_exp]
  have hlim : Tendsto (fun n : ℕ => Real.log ((2 * k - 1 : ℕ) : ℝ) + Real.log 2 / n) atTop
      (𝓝 (Real.log ((2 * k - 1 : ℕ) : ℝ) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at hlim
  refine le_of_tendsto_of_tendsto ((u_subadditive hk).tendsto_lim (bddBelow_u hk)) hlim ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne', u, mul_comm, ← Real.log_pow,
    ← Real.log_mul (pow_pos hb n).ne' (by norm_num)]
  apply Real.log_le_log (by exact_mod_cast one_le_f n hk)
  have := f_le_two_mul n hk
  calc (f n k : ℝ) ≤ ((2 * (2 * k - 1) ^ n : ℕ) : ℝ) := by exact_mod_cast this
    _ = _ := by push_cast; ring

/-! ### Lower bounds from bridges (Hammersley–Welsh) -/

section Bridges

/-- A *bridge* in direction `i`: a self-avoiding walk whose `i`-th coordinate after `j ≥ 1` steps
is strictly above its start and at most its end. -/
def IsBridge (i : Fin k) {n : ℕ} (w : Fin n → Step k) : Prop :=
  IsSAW w ∧ ∀ j, 1 ≤ j → j ≤ n → 0 < pos w j i ∧ pos w j i ≤ pos w n i

instance (i : Fin k) {n : ℕ} : DecidablePred (@IsBridge k i n) := fun w => by
  unfold IsBridge; infer_instance

/-- The bridges of `n` steps in direction `i`. -/
def bridges (i : Fin k) (n : ℕ) : Finset (Fin n → Step k) := univ.filter (IsBridge i)

/-- `b(n)`: the number of bridges of `n` steps in direction `i`. -/
def b (i : Fin k) (n : ℕ) : ℕ := (bridges i n).card

lemma pos_zero {n : ℕ} (w : Fin n → Step k) : pos w 0 = 0 := by simp [pos]

lemma IsBridge.le_end {i : Fin k} {n : ℕ} {w : Fin n → Step k} (hw : IsBridge i w) {j : ℕ}
    (hj : j ≤ n) : pos w j i ≤ pos w n i ∧ 0 ≤ pos w j i := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [pos_zero]
    · simpa [pos_zero] using (hw.2 n hn0 le_rfl).1.le
  · exact ⟨(hw.2 j hj0 hj).2, (hw.2 j hj0 hj).1.le⟩

lemma left_append {m n : ℕ} (t : Fin m → Step k) (u : Fin n → Step k) :
    left (Fin.append t u) = t := by
  funext j; simp [left]

lemma right_append {m n : ℕ} (t : Fin m → Step k) (u : Fin n → Step k) :
    right (Fin.append t u) = u := by
  funext j; simp [right]

/-- Concatenating two bridges gives a bridge. -/
lemma IsBridge.append {i : Fin k} {m n : ℕ} {t : Fin m → Step k} {u : Fin n → Step k}
    (ht : IsBridge i t) (hu : IsBridge i u) : IsBridge i (Fin.append t u) := by
  set w := Fin.append t u
  have hL : ∀ j, j ≤ m → pos w j = pos t j := fun j hj => by
    rw [← pos_left w hj, left_append]
  have hR : ∀ j, pos w (m + j) = pos t m + pos u j := fun j => by
    rw [pos_add, right_append, hL m le_rfl]
  -- every point of the second half lies strictly beyond every point of the first half
  have hsep : ∀ a, a ≤ m → ∀ j, 1 ≤ j → j ≤ n → pos w a i < pos w (m + j) i := by
    intro a ha j hj1 hjn
    rw [hL a ha, hR j, Pi.add_apply]
    have := (ht.le_end ha).1
    have := (hu.2 j hj1 hjn).1
    linarith
  refine ⟨?_, ?_⟩
  · -- self-avoidance, by cases on which halves the two times lie in
    have key : ∀ a, a ≤ m + n → ∀ b, b ≤ m + n → a ≤ b → pos w a = pos w b → a = b := by
      intro a ha b hb hab h
      by_cases hbm : b ≤ m
      · rw [hL a (by omega), hL b hbm] at h
        exact ht.1 a (by omega) b hbm h
      · obtain ⟨j, rfl⟩ : ∃ j, b = m + j := ⟨b - m, by omega⟩
        by_cases ham : a ≤ m
        · have := hsep a ham j (by omega) (by omega)
          rw [h] at this; exact absurd this (lt_irrefl _)
        · obtain ⟨j', rfl⟩ : ∃ j', a = m + j' := ⟨a - m, by omega⟩
          rw [hR, hR] at h
          have := hu.1 j' (by omega) j (by omega) (add_left_cancel h)
          omega
    intro a ha b hb h
    rcases le_total a b with hab | hab
    · exact key a ha b hb hab h
    · exact (key b hb a ha hab h.symm).symm
  · intro j hj1 hjn
    have hend : pos w (m + n) i = pos t m i + pos u n i := by rw [hR, Pi.add_apply]
    have hu0 := (hu.le_end (le_refl n)).2
    by_cases hjm : j ≤ m
    · rw [hL j hjm, hend]
      have := (ht.2 j hj1 hjm)
      constructor <;> linarith
    · obtain ⟨j', rfl⟩ : ∃ j', j = m + j' := ⟨j - m, by omega⟩
      rw [hR, hend, Pi.add_apply]
      have := hu.2 j' (by omega) (by omega)
      have := (ht.le_end (le_refl m)).2
      constructor <;> linarith

/-- Bridges are supermultiplicative: `b(m) b(n) ≤ b(m + n)`. -/
theorem b_supermul (i : Fin k) (m n : ℕ) : b i m * b i n ≤ b i (m + n) := by
  unfold b
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => Fin.append p.1 p.2) ?_ ?_
  · rintro ⟨t, u⟩ h
    simp only [bridges, coe_product, coe_filter, mem_univ, true_and, Set.mem_prod,
      Set.mem_ofPred_eq] at h
    simpa [bridges] using h.1.append h.2
  · rintro ⟨t, u⟩ _ ⟨t', u'⟩ _ h
    simp only at h
    have h1 := left_append t u; have h2 := right_append t u
    rw [h] at h1 h2
    rw [left_append] at h1; rw [right_append] at h2
    rw [h1, h2]

lemma b_pow_le (i : Fin k) (n m : ℕ) : b i n ^ m ≤ b i (n * m) := by
  induction m with
  | zero =>
    calc b i n ^ 0 = 1 := pow_zero _
      _ ≤ b i 0 := by
        apply card_pos.2
        refine ⟨fun j => j.elim0, ?_⟩
        simp only [bridges, mem_filter, mem_univ, true_and]
        refine ⟨fun a ha c hc _ => by omega, fun j hj hj0 => by omega⟩
      _ = b i (n * 0) := by rw [mul_zero]
  | succ m ih =>
    calc b i n ^ (m + 1) = b i n ^ m * b i n := pow_succ _ _
      _ ≤ b i (n * m) * b i n := Nat.mul_le_mul_right _ ih
      _ ≤ b i (n * m + n) := b_supermul i _ _
      _ = b i (n * (m + 1)) := by ring_nf

lemma b_le_f (i : Fin k) (n : ℕ) : b i n ≤ f n k :=
  card_le_card fun w hw => by
    simp only [bridges, saws, mem_filter, mem_univ, true_and] at hw ⊢
    exact hw.1

/-- **Bridge lower bound.** `b(n)^{1/n} ≤ C_k` for every `n`: every exact count of bridges gives
a rigorous lower bound on the connective constant. -/
theorem root_b_le_connectiveConstant (hk : 1 ≤ k) (i : Fin k) {n : ℕ} (hn : n ≠ 0) :
    (b i n : ℝ) ^ (1 / (n : ℝ)) ≤ connectiveConstant k := by
  have hsub : Tendsto (fun m : ℕ => n * (m + 1)) atTop atTop :=
    (tendsto_add_atTop_nat 1).const_mul_atTop' (Nat.pos_of_ne_zero hn)
  refine ge_of_tendsto ((tendsto_connectiveConstant hk).comp hsub) (Eventually.of_forall ?_)
  intro m
  simp only [Function.comp]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hm' : (0 : ℝ) < m + 1 := by positivity
  calc (b i n : ℝ) ^ (1 / (n : ℝ)) = ((b i n : ℝ) ^ (m + 1)) ^ (1 / ((n * (m + 1) : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; field_simp
    _ ≤ (f (n * (m + 1)) k : ℝ) ^ (1 / ((n * (m + 1) : ℕ) : ℝ)) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        exact_mod_cast (b_pow_le i n (m + 1)).trans (b_le_f i _)

end Bridges

/-- **Erdős Problem 528** (open): determine `C_k`. What is known and proved here: the limit
exists and `k ≤ C_k ≤ 2k - 1`. -/
theorem erdos_528_known (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (connectiveConstant k)) ∧
      (k : ℝ) ≤ connectiveConstant k ∧ connectiveConstant k ≤ 2 * k - 1 :=
  ⟨tendsto_connectiveConstant hk, le_connectiveConstant hk, connectiveConstant_le hk⟩

end Erdos528
