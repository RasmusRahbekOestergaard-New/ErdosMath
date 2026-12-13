import Mathlib

/-!
# Counting pairs of `k`-subsets by their overlap

Wasserman and Faust (p. 578) note that among the `k`-subgraphs of a digraph on `g` nodes there
are `C(g,k) · C(g-k,k-j) · C(k,j)` ordered pairs `(K, L)` that share exactly `j` nodes. This file
proves that count, which is the combinatorial input to Holland and Leinhardt's theorem.
-/

open Finset

namespace HollandLeinhardt

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `k`-subsets of the node set: the node sets of the `k`-subgraphs. -/
abbrev subsets (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) : Finset (Finset V) :=
  powersetCard k univ

/-- The ordered pairs `(K, L)` of `k`-subsets with exactly `j` nodes in common. -/
abbrev pairsWith (V : Type*) [Fintype V] [DecidableEq V] (k j : ℕ) :
    Finset (Finset V × Finset V) :=
  {p ∈ subsets V k ×ˢ subsets V k | #(p.1 ∩ p.2) = j}

/-- For a fixed `k`-set `K` there are `C(k,j) · C(g-k,k-j)` `k`-sets meeting it in `j` nodes. -/
theorem card_filter_inter_eq {k : ℕ} (K : Finset V) (hK : #K = k) (j : ℕ) :
    #{L ∈ subsets V k | #(K ∩ L) = j} = k.choose j * (Fintype.card V - k).choose (k - j) := by
  rcases lt_or_ge k j with hjk | hjk
  · rw [Nat.choose_eq_zero_of_lt hjk, zero_mul, card_eq_zero, filter_eq_empty_iff]
    intro L _ h
    have := card_le_card (inter_subset_left : K ∩ L ⊆ K)
    omega
  have hc : #Kᶜ = Fintype.card V - k := by rw [card_compl, hK]
  rw [← hK, ← card_powersetCard, hK, ← hc, ← card_powersetCard, ← card_product]
  symm
  refine card_nbij' (fun p => p.1 ∪ p.2) (fun L => (K ∩ L, L \ K)) ?_ ?_ ?_ ?_
  · rintro ⟨A, B⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
    obtain ⟨⟨hA, hAc⟩, hB, hBc⟩ := h
    have hdisj : Disjoint A B := disjoint_of_subset_left hA
      (disjoint_of_subset_right hB disjoint_compl_right)
    have hKB : K ∩ B = ∅ := by
      ext x; simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hx hxB; exact (mem_compl.mp (hB hxB)) hx
    have hKA : K ∩ A = A := inter_eq_right.mpr hA
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard, subset_univ, true_and]
    refine ⟨by rw [card_union_of_disjoint hdisj]; omega, ?_⟩
    rw [inter_union_distrib_left, hKB, union_empty, hKA, hAc]
  · intro L hL
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard, subset_univ, true_and] at hL
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    refine ⟨⟨inter_subset_left, hL.2⟩, ?_, ?_⟩
    · intro x hx; simp only [mem_sdiff] at hx; exact mem_compl.mpr hx.2
    · have := card_sdiff_add_card_inter L K
      rw [inter_comm] at this; omega
  · rintro ⟨A, B⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
    obtain ⟨⟨hA, -⟩, hB, -⟩ := h
    simp only [Prod.mk.injEq]
    constructor
    · ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx, hx' | hx'⟩
        · exact hx'
        · exact absurd hx (mem_compl.mp (hB hx'))
      · intro hx; exact ⟨hA hx, Or.inl hx⟩
    · ext x; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx' | hx', hx⟩
        · exact absurd (hA hx') hx
        · exact hx'
      · intro hx; exact ⟨Or.inr hx, mem_compl.mp (hB hx)⟩
  · intro L _
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto

/-- **Pair count** (Wasserman–Faust, p. 578): there are `C(g,k) · C(g-k,k-j) · C(k,j)` ordered
pairs of `k`-subgraphs of a digraph on `g` nodes with exactly `j` nodes in common. -/
theorem card_pairsWith (k j : ℕ) :
    #(pairsWith V k j) = (Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) *
      k.choose j := by
  rw [card_filter, sum_product]
  have : ∀ K ∈ subsets V k, (∑ L ∈ subsets V k, if #(K ∩ L) = j then 1 else 0)
      = (Fintype.card V - k).choose (k - j) * k.choose j := by
    intro K hK
    rw [← card_filter, card_filter_inter_eq K (mem_powersetCard.mp hK).2, mul_comm]
  rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, smul_eq_mul, mul_assoc]

/-- Vandermonde's identity in the form used to pass between (14.17) and its grouped form:
`∑_{j=0}^{k} C(g-k,k-j) C(k,j) = C(g,k)` when `k ≤ g`. -/
theorem sum_choose_overlap {g k : ℕ} (hk : k ≤ g) :
    ∑ j ∈ range (k + 1), (g - k).choose (k - j) * k.choose j = g.choose k := by
  have h := Nat.add_choose_eq k (g - k) k
  rw [Nat.add_sub_cancel' hk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => k.choose a * (g - k).choose b)] at h
  rw [h]; exact sum_congr rfl fun j _ => mul_comm _ _

/-- The only pairs of `k`-subsets sharing all `k` nodes are the diagonal pairs `(K, K)`. -/
theorem pairsWith_self (k : ℕ) :
    pairsWith V k k = (subsets V k).map ⟨fun K => (K, K), fun _ _ h => (Prod.mk.inj h).1⟩ := by
  ext ⟨K, L⟩
  simp only [mem_filter, mem_product, mem_powersetCard, subset_univ, true_and, mem_map]
  constructor
  · rintro ⟨⟨hK, hL⟩, h⟩
    have h1 : K ∩ L = K := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : K ∩ L = L := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact ⟨K, hK, by rw [← h2, h1]; rfl⟩
  · rintro ⟨K', hK', h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨⟨hK', hK'⟩, by rw [inter_self, hK']⟩

end HollandLeinhardt
