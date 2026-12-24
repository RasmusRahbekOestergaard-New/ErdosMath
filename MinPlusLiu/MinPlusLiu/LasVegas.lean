/-
Section 10 (Las Vegas bound): a batch adds at most as many new names as the current prefix, so
the probability that the first `t` names in score order are all new is at most `2⁻ᵗ`.

* `two_pow_mul_choose_le`: `2ᵗ · C(a, t) ≤ C(a + b, t)` for `a ≤ b`.
* `card_superset_mul_choose`: among the `a`-subsets of an `n`-set, those containing a fixed
  `t`-set number `C(n − t, a − t)`.
* `two_pow_mul_card_superset_le`: the counting form of the probability bound. Placing the `a` new
  names uniformly among `n = a + b ≥ 2a` names, at most a `2⁻ᵗ` fraction of placements make a
  fixed set of `t` positions all new.
-/
import Mathlib

namespace MinPlusLiu

open Finset

/-- `2ᵗ (a)ₜ ≤ (a + b)ₜ` for `a ≤ b`, falling factorials. -/
theorem two_pow_mul_descFactorial_le (a b : ℕ) (hab : a ≤ b) :
    ∀ t, 2 ^ t * a.descFactorial t ≤ (a + b).descFactorial t
  | 0 => by simp
  | t + 1 => by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
    have ih := two_pow_mul_descFactorial_le a b hab t
    have h : 2 * (a - t) ≤ a + b - t := by omega
    calc 2 ^ t * 2 * ((a - t) * a.descFactorial t)
        = (2 * (a - t)) * (2 ^ t * a.descFactorial t) := by ring
      _ ≤ (a + b - t) * (a + b).descFactorial t := Nat.mul_le_mul h ih

/-- Section 10: `2ᵗ · C(a, t) ≤ C(a + b, t)` when `a ≤ b`. -/
theorem two_pow_mul_choose_le (a b t : ℕ) (hab : a ≤ b) :
    2 ^ t * a.choose t ≤ (a + b).choose t := by
  have h := two_pow_mul_descFactorial_le a b hab t
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  have hf : 0 < t.factorial := Nat.factorial_pos t
  have : t.factorial * (2 ^ t * a.choose t) ≤ t.factorial * (a + b).choose t := by
    calc t.factorial * (2 ^ t * a.choose t) = 2 ^ t * (t.factorial * a.choose t) := by ring
      _ ≤ _ := h
  exact Nat.le_of_mul_le_mul_left this hf

/-- The `a`-subsets of `s` that contain a fixed `T ⊆ s` with `#T ≤ a` correspond to the
`(a − #T)`-subsets of `s \ T`. -/
theorem card_superset (α : Type*) [DecidableEq α] (s T : Finset α) (hT : T ⊆ s) (a : ℕ)
    (ha : T.card ≤ a) :
    ((s.powersetCard a).filter (fun N => T ⊆ N)).card = (s.card - T.card).choose (a - T.card) := by
  rw [← Finset.card_sdiff_of_subset hT, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun N _ => N \ T) ?_ ?_ ?_
  · intro N hN
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hN
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff hN.1.1 le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hN.2, hN.1.2]
  · intro N₁ h₁ N₂ h₂ he
    rw [Finset.mem_filter] at h₁ h₂
    rw [← Finset.sdiff_union_of_subset h₁.2, ← Finset.sdiff_union_of_subset h₂.2, he]
  · intro M hM
    rw [Finset.mem_powersetCard] at hM
    refine ⟨M ∪ T, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      have hdisj : Disjoint M T := by
        rw [Finset.disjoint_left]; intro x hx hxT
        exact (Finset.mem_sdiff.mp (hM.1 hx)).2 hxT
      refine ⟨⟨Finset.union_subset (fun x hx => (Finset.mem_sdiff.mp (hM.1 hx)).1) hT, ?_⟩,
        Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hM.2]; omega
    · have hdisj : Disjoint M T := by
        rw [Finset.disjoint_left]; intro x hx hxT
        exact (Finset.mem_sdiff.mp (hM.1 hx)).2 hxT
      exact Finset.union_sdiff_cancel_right hdisj

/-- Section 10, "at least `t` strict improvements require the first `t` in score order to be new;
the probability is at most `2⁻ᵗ`": place `a` new names among the `n = #s` names of the union of
old and new ones, with `2a ≤ n` (each batch is at most the current prefix). For a fixed set `T` of
`t` positions, at most a `2⁻ᵗ` fraction of the `C(n, a)` equally likely placements make every
position of `T` new. -/
theorem two_pow_mul_card_superset_le (α : Type*) [DecidableEq α] (s T : Finset α) (hT : T ⊆ s)
    (a : ℕ) (hbatch : 2 * a ≤ s.card) :
    2 ^ T.card * ((s.powersetCard a).filter (fun N => T ⊆ N)).card ≤ (s.powersetCard a).card := by
  rw [Finset.card_powersetCard]
  set n := s.card
  set t := T.card
  by_cases hta : t ≤ a
  · rw [card_superset α s T hT a hta]
    have htn : t ≤ n := Finset.card_le_card hT
    -- `C(n, a) C(a, t) = C(n, t) C(n − t, a − t)`
    have hid : n.choose a * a.choose t = n.choose t * (n - t).choose (a - t) :=
      Nat.choose_mul hta
    have hpos : 0 < n.choose t := Nat.choose_pos htn
    have hb := two_pow_mul_choose_le a (n - a) t (by omega)
    rw [Nat.add_sub_cancel' (by omega : a ≤ n)] at hb
    have : n.choose t * (2 ^ t * (n - t).choose (a - t)) ≤ n.choose t * n.choose a := by
      calc n.choose t * (2 ^ t * (n - t).choose (a - t))
          = 2 ^ t * (n.choose t * (n - t).choose (a - t)) := by ring
        _ = 2 ^ t * (n.choose a * a.choose t) := by rw [hid]
        _ = (2 ^ t * a.choose t) * n.choose a := by ring
        _ ≤ n.choose t * n.choose a := Nat.mul_le_mul_right _ hb
    exact Nat.le_of_mul_le_mul_left this hpos
  · have : (s.powersetCard a).filter (fun N => T ⊆ N) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro N hN hTN
      rw [Finset.mem_powersetCard] at hN
      have := Finset.card_le_card hTN
      omega
    rw [this]; simp

end MinPlusLiu
