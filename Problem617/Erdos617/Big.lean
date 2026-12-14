import Erdos617.Q19

/-!
# Erdős Problem 617, r = 6: the 25-, 24- and 31-vertex lemmas

* `H25` (Sneiderman, Proposition 5.1): admissible, 25 vertices, `α ≤ 4`, at most 81 edges ⟹ `K6`.
* `P4`  (Sneiderman, Proposition 5.2): admissible, 24 vertices, `α ≤ 4`, at most 70 edges ⟹ `K6`.
* `T31` (Sneiderman, Proposition 6.1): admissible, 31 vertices, `α ≤ 5` ⟹ at least 97 edges.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Averaging inside the non-neighbourhood of a minimum-degree vertex, then applying a lemma on
`q` vertices. -/
lemma avg_apply {U : Finset V} (q : ℕ) (hq : q ≤ U.card) (bound : ℕ)
    (havg : P G U * (q * (q - 1)) < (bound + 1) * (U.card * (U.card - 1)))
    (L : ∀ S ⊆ U, S.card = q → P G S ≤ bound → HasK6 G S) : HasK6 G U := by
  obtain ⟨S, hSU, hSc, hS⟩ := exists_subset_avg (G := G) U q hq
  refine (L S hSU hSc ?_).mono hSU
  by_contra h
  push Not at h
  have : (bound + 1) * (U.card * (U.card - 1)) ≤ P G S * (U.card * (U.card - 1)) :=
    Nat.mul_le_mul_right _ h
  omega

theorem H25 {W : Finset V} (hA : Adm G W) (hc : W.card = 25) (hα : AlphaLe G W 4)
    (hP : P G W ≤ 162) : HasK6 G W := by
  by_contra hK
  obtain ⟨v, hv, hmin⟩ := exists_mindeg (G := G) (W := W) (Finset.card_pos.mp (by omega))
  have hmd := mindeg_le (G := G) hv hmin
  rw [hc] at hmd
  have hUα : AlphaLe G (nn G v W) 3 := alpha_nn hv hα
  have hUA : Adm G (nn G v W) := hA.mono (nn_subset v W)
  have hUc : (nn G v W).card = 24 - dg G v W := by have := card_split (G := G) hv; omega
  have hacc := accounting (G := G) hv hmin
  have hUK : ¬ HasK6 G (nn G v W) := fun h => hK (h.mono (nn_subset v W))
  have L19 : ∀ S ⊆ nn G v W, S.card = 19 → P G S ≤ 132 → HasK6 G S :=
    fun S hS hSc hSP => Q19 (hUA.mono hS) hSc (hUα.mono hS) hSP
  have hd6 : dg G v W ≤ 6 := by omega
  by_cases hd5 : dg G v W ≤ 5
  · apply hUK
    refine avg_apply 19 (by omega) 132 ?_ L19
    rw [hUc]
    generalize dg G v W = d at hacc hd5
    interval_cases d <;> simp at hacc ⊢ <;> omega
  have hd6' : dg G v W = 6 := by omega
  have hcap := local_cap hA hv hd6'
  have hms := mindeg_sum (G := G) hv hmin
  have hsplit := P_split (G := G) hv
  rw [hd6'] at hms hsplit hUc
  exact hUK (P3 hUA hUc hUα (by omega))

theorem P4 {W : Finset V} (hA : Adm G W) (hc : W.card = 24) (hα : AlphaLe G W 4)
    (hP : P G W ≤ 140) : HasK6 G W := by
  by_contra hK
  obtain ⟨v, hv, hmin⟩ := exists_mindeg (G := G) (W := W) (Finset.card_pos.mp (by omega))
  have hmd := mindeg_le (G := G) hv hmin
  rw [hc] at hmd
  have hUα : AlphaLe G (nn G v W) 3 := alpha_nn hv hα
  have hUA : Adm G (nn G v W) := hA.mono (nn_subset v W)
  have hUc : (nn G v W).card = 23 - dg G v W := by have := card_split (G := G) hv; omega
  have hacc := accounting (G := G) hv hmin
  have hUK : ¬ HasK6 G (nn G v W) := fun h => hK (h.mono (nn_subset v W))
  have L19 : ∀ S ⊆ nn G v W, S.card = 19 → P G S ≤ 132 → HasK6 G S :=
    fun S hS hSc hSP => Q19 (hUA.mono hS) hSc (hUα.mono hS) hSP
  have hd5 : dg G v W ≤ 5 := by omega
  by_cases hd4 : dg G v W ≤ 4
  · apply hUK
    refine avg_apply 19 (by omega) 132 ?_ L19
    rw [hUc]
    generalize dg G v W = d at hacc hd4
    interval_cases d <;> simp at hacc ⊢ <;> omega
  have hd5' : dg G v W = 5 := by omega
  -- `N[v]` is not a `K6`, so `N` spans at most nine edges
  have hPN : P G (nb G v W) ≤ 18 := by
    by_contra h
    have hle := P_le (G := G) (nb G v W)
    rw [card_nb, hd5'] at hle
    have hq : Clq G (nb G v W) := clq_of_P (by rw [card_nb, hd5']; have := P_even (G := G) (nb G v W); rcases this with ⟨k, hk⟩; omega)
    exact hK (k6_of_nb hv subset_rfl (by rw [card_nb]; omega) hq)
  have hms := mindeg_sum (G := G) hv hmin
  have hsplit := P_split (G := G) hv
  rw [hd5'] at hms hsplit hUc
  exact hUK (P3 hUA hUc hUα (by omega))

/-- Removing a `K6` from an admissible set. -/
lemma peel {W : Finset V} {s : ℕ} (hA : Adm G W) (hα : AlphaLe G W (s + 1)) (hs : s ≤ 4)
    (hK : HasK6 G W) :
    ∃ W' ⊆ W, W'.card + 6 = W.card ∧ AlphaLe G W' s ∧ P G W' + 30 ≤ P G W := by
  obtain ⟨B, hBW, hBc, hBq⟩ := hK
  exact ⟨W \ B, Finset.sdiff_subset, peel_card hBW hBc, peel_alpha hA hα hs hBW hBc hBq,
    peel_P hBW hBc hBq⟩

/-- In an admissible set with independence number two, a `K6` forces the rest to be a clique. -/
lemma no_k6_thirteen {C : Finset V} (hA : Adm G C) (hc : C.card = 13) (hα : AlphaLe G C 2) :
    ¬ HasK6 G C := by
  rintro ⟨B, hBC, hBc, hBq⟩
  have hDc : (C \ B).card = 7 := by have := peel_card hBC hBc; omega
  by_cases hDq : Clq G (C \ B)
  · have := hA _ Finset.sdiff_subset hDc
    rw [P_of_clq hDq, hDc] at this
    omega
  · obtain ⟨x, hx, y, hy, hxy, nxy⟩ := exists_nonadj_pair hDq
    have hxB : x ∉ B := (Finset.mem_sdiff.mp hx).2
    have hyB : y ∉ B := (Finset.mem_sdiff.mp hy).2
    have h1 := hA.dg_clq6_le_one hBC hBc hBq (Finset.sdiff_subset hx) hxB
    have h2 := hA.dg_clq6_le_one hBC hBc hBq (Finset.sdiff_subset hy) hyB
    have hcov := cover_two_alpha2 hBC (Finset.sdiff_subset hx) (Finset.sdiff_subset hy) hxB hyB
      hxy nxy hα
    omega

theorem T31 {W : Finset V} (hA : Adm G W) (hc : W.card = 31) (hα : AlphaLe G W 5) :
    194 ≤ P G W := by
  by_contra hlt
  have hP : P G W ≤ 192 := by
    obtain ⟨k, hk⟩ := P_even (G := G) W; omega
  -- a first `K6`
  have hK1 : HasK6 G W := by
    by_contra hK
    obtain ⟨v, hv, hmin⟩ := exists_mindeg (G := G) (W := W) (Finset.card_pos.mp (by omega))
    have hmd := mindeg_le (G := G) hv hmin
    rw [hc] at hmd
    have hUα : AlphaLe G (nn G v W) 4 := alpha_nn hv hα
    have hUA : Adm G (nn G v W) := hA.mono (nn_subset v W)
    have hUc : (nn G v W).card = 30 - dg G v W := by have := card_split (G := G) hv; omega
    have hacc := accounting (G := G) hv hmin
    have hUK : ¬ HasK6 G (nn G v W) := fun h => hK (h.mono (nn_subset v W))
    have L25 : ∀ S ⊆ nn G v W, S.card = 25 → P G S ≤ 162 → HasK6 G S :=
      fun S hS hSc hSP => H25 (hUA.mono hS) hSc (hUα.mono hS) hSP
    have hd6 : dg G v W ≤ 6 := by omega
    by_cases hd5 : dg G v W ≤ 5
    · apply hUK
      refine avg_apply 25 (by omega) 162 ?_ L25
      rw [hUc]
      generalize dg G v W = d at hacc hd5
      interval_cases d <;> simp at hacc ⊢ <;> omega
    have hd6' : dg G v W = 6 := by omega
    have hcap := local_cap hA hv hd6'
    have hms := mindeg_sum (G := G) hv hmin
    have hsplit := P_split (G := G) hv
    rw [hd6'] at hms hsplit hUc
    exact hUK (P4 hUA hUc hUα (by omega))
  -- peel three cliques
  obtain ⟨W1, hW1, hW1c, hW1α, hW1P⟩ := peel hA (s := 4) hα (by omega) hK1
  have hA1 : Adm G W1 := hA.mono hW1
  have hK2 := H25 hA1 (by omega) hW1α (by omega)
  obtain ⟨W2, hW2, hW2c, hW2α, hW2P⟩ := peel hA1 (s := 3) hW1α (by omega) hK2
  have hA2 : Adm G W2 := hA1.mono hW2
  have hK3 := Q19 hA2 (by omega) hW2α (by omega)
  obtain ⟨C, hC, hCc, hCα, hCP⟩ := peel hA2 (s := 2) hW2α (by omega) hK3
  have hAC : Adm G C := hA2.mono hC
  have hCc' : C.card = 13 := by omega
  have hCK := no_k6_thirteen hAC hCc' hCα
  -- every vertex of `C` has at least seven neighbours, and some has exactly seven
  have hdeg : ∀ x ∈ C, 7 ≤ dg G x C := by
    intro x hx; have := dg_ge_of_alpha2 hx hCα hCK; omega
  by_cases hex : ∃ x ∈ C, dg G x C = 7
  · obtain ⟨x, hx, hx7⟩ := hex
    have hx5 : (nn G x C).card = 5 := by have := card_split (G := G) hx; omega
    exact terminal hAC hCα hCK hx hx5 (by omega)
  · push Not at hex
    have : 8 * 13 ≤ P G C := by
      rw [P_eq_sum]
      calc 8 * 13 = ∑ _x ∈ C, 8 := by rw [Finset.sum_const, smul_eq_mul, hCc']
        _ ≤ _ := Finset.sum_le_sum (fun x hx => by have := hdeg x hx; have := hex x hx; omega)
    omega

end Erdos617
