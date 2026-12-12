import Erdos128.StrongSlab

/-!
# Erdős Problem 128: blow-ups of the Grötzsch graph

The Grötzsch graph on `Fin 11` has:
* the outer cycle `u_i = i` (`i < 5`);
* `w_i = 5 + i`, adjacent to `u_{i-1}` and `u_{i+1}`;
* the apex `z = 10`, adjacent to every `w_i`.

## Results

* `grotzsch_cliqueFree`: it is triangle-free.
* `outer_isInducedC5`: `u₀ … u₄` is an induced 5-cycle, so `exists_half_le_strong` and the slab
  lemmas apply.
* `grotzsch_apex_zero` (**apex weight 0**): if `x z = 0`, some half has edge weight at most
  `1/50`. Folding `w_i ↦ u_i` is a homomorphism of `G - z` to `C₅`.
* `grotzsch_Hstar` (**the half `H*`**): for D₅-symmetric weights `a` (on each `u_i`), `b` (on
  each `w_i`), `c` (on `z`) with `c ≤ 1/6` and `2b + 3c/25 ≤ 7/50` (these force `b ≤ 1/10 + 2c/5`),
  the half `U₀ U₂ W₀ W₂ Z + (1/10 - 3c/5)·U₃` has edge weight `1/50 - c·(7/50 - 2b - 3c/25) ≤ 1/50`.
-/

namespace Erdos128.Slab

open Finset

/-- The 20 edges of the Grötzsch graph. -/
def grotzschEdges : List (Fin 11 × Fin 11) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
   (5, 4), (5, 1), (6, 0), (6, 2), (7, 1), (7, 3), (8, 2), (8, 4), (9, 3), (9, 0),
   (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)]

/-- The Grötzsch graph. -/
def grotzsch : SimpleGraph (Fin 11) where
  Adj a b := (a, b) ∈ grotzschEdges ∨ (b, a) ∈ grotzschEdges
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by decide⟩

instance : DecidableRel grotzsch.Adj := fun a b =>
  inferInstanceAs (Decidable ((a, b) ∈ grotzschEdges ∨ (b, a) ∈ grotzschEdges))

theorem grotzsch_no_triangle : ∀ a b c : Fin 11,
    grotzsch.Adj a b → grotzsch.Adj a c → grotzsch.Adj b c → False := by decide

theorem grotzsch_cliqueFree : grotzsch.CliqueFree 3 := by
  intro t ht
  rw [SimpleGraph.is3Clique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := ht
  exact grotzsch_no_triangle a b c hab hac hbc

/-- The outer cycle `u₀ … u₄`. -/
def outer (i : Fin 5) : Fin 11 := Fin.castLE (by norm_num : 5 ≤ 11) i

theorem outer_isInducedC5 : IsInducedC5 grotzsch outer where
  inj := Fin.castLE_injective (by norm_num)
  adj := by decide

/-- The fold `u_i ↦ i`, `w_i ↦ i`, `z ↦ 0`. -/
def apexFold : Fin 11 → Fin 5 := ![0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0]

/-- Only edges at the apex fail to fold onto `C₅`. -/
theorem apexFold_bad : ∀ a b : Fin 11,
    grotzsch.Adj a b → ¬ cycAdj (apexFold a) (apexFold b) → a = 10 ∨ b = 10 := by decide

/-- **Apex weight 0.** If the apex carries no weight, some half has edge weight at most `1/50`. -/
theorem grotzsch_apex_zero (x : Fin 11 → ℝ) (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (hz : x 10 = 0) :
    ∃ y : Fin 11 → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW grotzsch y ≤ 1 / 50 := by
  refine exists_half_le_of_badIn_eq_zero hx0 hx1 apexFold ?_
  unfold badIn
  rw [div_eq_zero_iff]; left
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  split_ifs with h
  · rcases apexFold_bad a b h.1 h.2.1 with rfl | rfl <;> simp [hz]
  · rfl

/-- **The half `H*`** for D₅-symmetric weights near the balanced outer `C₅`. -/
theorem grotzsch_Hstar (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 5 * a + 5 * b + c = 1) (hc6 : c ≤ 1 / 6)
    (hreg : 2 * b + 3 * c / 25 ≤ 7 / 50) :
    ∃ y : Fin 11 → ℝ,
      (∀ v, 0 ≤ y v ∧ y v ≤ (![a, a, a, a, a, b, b, b, b, b, c] : Fin 11 → ℝ) v) ∧
      ∑ v, y v = 1 / 2 ∧ edgeW grotzsch y ≤ 1 / 50 := by
  set t := 1 / 10 - 3 * c / 5 with ht
  have ht0 : 0 ≤ t := by linarith
  have hta : t ≤ a := by linarith
  refine ⟨![a, 0, a, t, 0, b, 0, b, 0, 0, c], fun v => ?_, ?_, ?_⟩
  · fin_cases v <;> simp [ha, hb, hc, ht0, hta]
  · simp [Fin.sum_univ_succ]; linarith
  · have hE : edgeW grotzsch ![a, 0, a, t, 0, b, 0, b, 0, 0, c] = t * (a + b) + 2 * b * c := by
      simp [edgeW, Fin.sum_univ_succ, grotzsch, grotzschEdges]
      ring
    rw [hE]
    have key : 1 / 50 - (t * (a + b) + 2 * b * c) = c * (7 / 50 - 2 * b - 3 * c / 25) := by
      rw [ht]
      have : a = (1 - 5 * b - c) / 5 := by linarith
      rw [this]; ring
    nlinarith [mul_nonneg hc (show (0 : ℝ) ≤ 7 / 50 - 2 * b - 3 * c / 25 by linarith)]

end Erdos128.Slab
