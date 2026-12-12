import Erdos128.Basic

/-!
# Erdős Problem 128: the blow-up case

We prove the conjecture for every graph that has a homomorphism to the 5-cycle `C₅`. These are
exactly the subgraphs of blow-ups of `C₅` with arbitrary (possibly empty) classes. They include
the balanced blow-ups of `C₅`, which show that the constant `1/50` is sharp, and all bipartite
graphs (blow-ups of `K₂ ⊆ C₅`).

**Theorem** (`not_denseOnHalves_of_hom_cycleGraph`). If `G →g C₅`, then `G` has a set of at
least `⌊n/2⌋` vertices spanning at most `n²/50` edges.

## Proof

Let `a₀, …, a₄` be the class sizes (the fibres of the homomorphism), indices mod 5. Rotate so
that `a₄ + a₁` (two non-adjacent classes, the neighbourhood of class 0) is the largest of the
five sums `a_{i-1} + a_{i+1}`, and reflect so that `a₁ ≤ a₄`. Put `s = a₁ + a₄` and
`h = ⌊n/2⌋`.

* If `s ≥ h`, the independent set `A₄ ∪ A₁` already is a sparse half.
* Otherwise take `t = h - s` vertices `T` of `A₂`, and `S = A₄ ∪ A₁ ∪ T`. The only edges inside
  `S` go between `T` and `A₁`, so `S` spans at most `t·a₁` edges. Maximality gives
  `a₁ ≥ a₂ ≥ n - 2s ≥ 2t` and `a₄ ≥ a₁`, hence `n ≥ 2s + 2t ≥ 4a₁ + 2t`, and
  `(4a₁ + 2t)² - 50·t·a₁ = 2(8a₁ - t)(a₁ - 2t) ≥ 0`.
-/

namespace Erdos128

open SimpleGraph Finset

/-! ### Arithmetic core -/

/-- The numerical heart of the argument: with the class sizes normalised as in the module
docstring, `t = ⌊n/2⌋ - (b₁ + b₄)` vertices fit in class 2, and `50·t·b₁ ≤ n²`. -/
theorem blowup_arith (b0 b1 b2 b3 b4 : ℕ)
    (h3 : b2 + b4 ≤ b4 + b1)
    (h4 : b3 + b0 ≤ b4 + b1) (hle : b1 ≤ b4) (hs : 2 * (b1 + b4) + 1 < b0 + b1 + b2 + b3 + b4) :
    2 * ((b0 + b1 + b2 + b3 + b4) / 2 - (b1 + b4)) ≤ b2 ∧
      50 * (((b0 + b1 + b2 + b3 + b4) / 2 - (b1 + b4)) * b1) ≤ (b0 + b1 + b2 + b3 + b4) ^ 2 := by
  set n := b0 + b1 + b2 + b3 + b4 with hn
  set t := n / 2 - (b1 + b4) with ht
  have h2t : 2 * t ≤ b2 := by omega
  refine ⟨h2t, ?_⟩
  have hw : 2 * t ≤ b1 := by omega
  have hn' : 4 * b1 + 2 * t ≤ n := by omega
  have key : 50 * (t * b1) ≤ (4 * b1 + 2 * t) ^ 2 := by
    nlinarith [Nat.mul_le_mul hw hw, Nat.mul_le_mul_left t hw]
  calc 50 * (t * b1) ≤ (4 * b1 + 2 * t) ^ 2 := key
    _ ≤ n ^ 2 := Nat.pow_le_pow_left hn' 2

/-! ### Counting edges -/

/-- If every edge of `G` inside `S` joins a vertex of `T` to a vertex of `Y`, then `S` spans at
most `|T|·|Y|` edges. -/
theorem induce_edgeSet_ncard_le_mul {V : Type*} {G : SimpleGraph V} {S T Y : Set V}
    (hT : T.Finite) (hY : Y.Finite)
    (h : ∀ p ∈ S, ∀ q ∈ S, G.Adj p q → p ∈ T ∧ q ∈ Y ∨ p ∈ Y ∧ q ∈ T) :
    (G.induce S).edgeSet.ncard ≤ T.ncard * Y.ncard := by
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    ← Set.ncard_prod]
  calc ((Sym2.map Subtype.val) '' (G.induce S).edgeSet).ncard
      ≤ ((fun pq : V × V => s(pq.1, pq.2)) '' (T ×ˢ Y)).ncard := by
        apply Set.ncard_le_ncard _ ((hT.prod hY).image _)
        rintro _ ⟨e, he, rfl⟩
        induction e using Sym2.ind with
        | _ p q =>
          rw [mem_edgeSet, comap_adj, Function.Embedding.subtype_apply] at he
          rcases h p p.2 q q.2 he with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · exact ⟨(p.1, q.1), ⟨hp, hq⟩, rfl⟩
          · exact ⟨(q.1, p.1), ⟨hq, hp⟩, Sym2.eq_swap⟩
    _ ≤ (T ×ˢ Y).ncard := Set.ncard_image_le (hT.prod hY)

/-! ### Symmetries of `C₅` -/

/-- Rotation `x ↦ x - i` is an automorphism of `C₅`. -/
def rotIso (i : Fin 5) : cycleGraph 5 ≃g cycleGraph 5 where
  toEquiv := Equiv.subRight i
  map_rel_iff' {x y} := by
    simp only [Equiv.subRight_apply, cycleGraph_adj, sub_sub_sub_cancel_right]

/-- Reflection `x ↦ -x` is an automorphism of `C₅`. -/
def negIso : cycleGraph 5 ≃g cycleGraph 5 where
  toEquiv := Equiv.neg _
  map_rel_iff' {x y} := by
    simp only [Equiv.neg_apply, cycleGraph_adj, neg_sub_neg]
    exact or_comm

/-- Size of the `k`-th class of a homomorphism to `C₅`. -/
noncomputable def classCard {V : Type*} {G : SimpleGraph V}
    (f : G →g cycleGraph 5) (k : Fin 5) : ℕ :=
  Nat.card {v // f v = k}

theorem classCard_comp {V : Type*} {G : SimpleGraph V}
    (f : G →g cycleGraph 5) (φ : cycleGraph 5 ≃g cycleGraph 5) (k : Fin 5) :
    classCard ((φ : cycleGraph 5 →g cycleGraph 5).comp f) k = classCard f (φ.symm k) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => φ.toEquiv.eq_symm_apply.symm)

/-! ### The normalised case -/

/-- The normalised case: `a₄ + a₁` is the largest sum `a_{i-1} + a_{i+1}` and `a₁ ≤ a₄`. -/
theorem not_denseOnHalves_of_hom_normalised {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : G →g cycleGraph 5)
    (hmax : ∀ j, classCard f (j - 1) + classCard f (j + 1) ≤ classCard f (-1) + classCard f 1)
    (hle : classCard f 1 ≤ classCard f (-1)) : ¬ DenseOnHalves G := by
  classical
  set b := classCard f with hb
  have e4 : (-1 : Fin 5) = 4 := rfl
  have h3 : b 2 + b 4 ≤ b 4 + b 1 := hmax 3
  have h4 : b 3 + b 0 ≤ b 4 + b 1 := hmax 4
  rw [e4] at hle
  -- the classes
  let C : Fin 5 → Finset V := fun k => {v | f v = k}
  have hC : ∀ k, (C k).card = b k := fun k => by
    simp only [C, hb, classCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hCmem : ∀ k v, v ∈ C k ↔ f v = k := fun k v => by simp [C]
  have hn : Fintype.card V = b 0 + b 1 + b 2 + b 3 + b 4 := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_coe.2
      (mem_univ _)), Fin.sum_univ_five]
    simp only [← hC, C]
  have hdisj : ∀ {j k}, j ≠ k → Disjoint (C j) (C k) := fun hjk => by
    rw [Finset.disjoint_left]
    intro v hj hk
    exact hjk ((hCmem _ v).1 hj ▸ (hCmem _ v).1 hk)
  intro hG
  by_cases hs : 2 * (b 1 + b 4) + 1 ≥ Fintype.card V
  · -- `A₁ ∪ A₄` is an independent half
    apply not_denseOnHalves_of_isIndepSet (s := ((C 1 ∪ C 4 : Finset V) : Set V)) _ _ hG
    · intro p hp q hq _ hpq
      have hp' : f p = 1 ∨ f p = 4 := by simpa [hCmem] using hp
      have hq' : f q = 1 ∨ f q = 4 := by simpa [hCmem] using hq
      have := f.map_rel hpq
      revert this
      rcases hp' with h | h <;> rcases hq' with h' | h' <;> rw [h, h'] <;> decide
    · rw [Set.ncard_coe_finset, card_union_of_disjoint (hdisj (by decide)), hC, hC]
      omega
  · -- add `t` vertices of `A₂`
    obtain ⟨h2t, hcost⟩ := blowup_arith _ _ _ _ _ h3 h4 hle (by omega)
    set t := (b 0 + b 1 + b 2 + b 3 + b 4) / 2 - (b 1 + b 4) with ht
    obtain ⟨T, hTC, hTcard⟩ := exists_subset_card_eq (s := C 2) (n := t) (by rw [hC]; omega)
    have hdT : ∀ k, k ≠ 2 → Disjoint (C k) T := fun k hk =>
      (hdisj hk).mono_right hTC
    let S : Finset V := C 4 ∪ C 1 ∪ T
    have hScard : S.card = b 4 + b 1 + t := by
      rw [card_union_of_disjoint, card_union_of_disjoint (hdisj (by decide)), hC, hC, hTcard]
      exact disjoint_union_left.2 ⟨hdT 4 (by decide), hdT 1 (by decide)⟩
    have hdense := hG (S : Set V) (by rw [Set.ncard_coe_finset, hScard]; omega)
    have hedges : (G.induce (S : Set V)).edgeSet.ncard ≤ t * b 1 := by
      have := induce_edgeSet_ncard_le_mul (G := G) (S := (S : Set V)) (T := (T : Set V))
        (Y := (C 1 : Set V)) T.finite_toSet (C 1).finite_toSet ?_
      · rwa [Set.ncard_coe_finset, Set.ncard_coe_finset, hTcard, hC] at this
      intro p hp q hq hpq
      have hp' : f p = 4 ∨ f p = 1 ∨ p ∈ T := by simpa [S, hCmem, or_assoc] using hp
      have hq' : f q = 4 ∨ f q = 1 ∨ q ∈ T := by simpa [S, hCmem, or_assoc] using hq
      have hadj := f.map_rel hpq
      have hT2 : ∀ x ∈ T, f x = 2 := fun x hx => (hCmem 2 x).1 (hTC hx)
      simp only [mem_coe, hCmem]
      rcases hp' with h | h | h <;> rcases hq' with h' | h' | h'
      all_goals first
        | (exfalso; revert hadj; rw [h, h']; decide)
        | (exfalso; revert hadj; rw [h, hT2 _ h']; decide)
        | (exfalso; revert hadj; rw [hT2 _ h, h']; decide)
        | (exfalso; revert hadj; rw [hT2 _ h, hT2 _ h']; decide)
        | (left; exact ⟨h, h'⟩)
        | (right; exact ⟨h, h'⟩)
    rw [hn] at hdense
    omega

/-! ### The general case -/

/-- Reduce to `a₁ ≤ a₄` by reflecting. -/
theorem not_denseOnHalves_of_hom_rotated {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : G →g cycleGraph 5)
    (hmax : ∀ j, classCard f (j - 1) + classCard f (j + 1) ≤ classCard f (-1) + classCard f 1) :
    ¬ DenseOnHalves G := by
  by_cases hle : classCard f 1 ≤ classCard f (-1)
  · exact not_denseOnHalves_of_hom_normalised f hmax hle
  · set g := (negIso : cycleGraph 5 →g cycleGraph 5).comp f
    have hg : ∀ k, classCard g k = classCard f (-k) := fun k => classCard_comp f negIso k
    apply not_denseOnHalves_of_hom_normalised g
    · intro j
      rw [hg, hg, hg, hg, neg_neg, neg_sub', add_comm (classCard f _), neg_add', sub_neg_eq_add]
      exact add_comm (classCard f 1) _ ▸ hmax (-j)
    · rw [hg, hg, neg_neg]
      omega

/-- **The blow-up case of Erdős Problem 128.** A graph with a homomorphism to `C₅` (a subgraph
of a blow-up of `C₅`, with any class sizes) is never dense on halves: some set of at least
`⌊n/2⌋` vertices spans at most `n²/50` edges. -/
theorem not_denseOnHalves_of_hom_cycleGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : G →g cycleGraph 5) : ¬ DenseOnHalves G := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ
    (fun i : Fin 5 => classCard f (i - 1) + classCard f (i + 1)) univ_nonempty
  set g := ((rotIso i : cycleGraph 5 ≃g cycleGraph 5) : cycleGraph 5 →g cycleGraph 5).comp f
  have hg : ∀ k, classCard g k = classCard f (k + i) := fun k => classCard_comp f (rotIso i) k
  apply not_denseOnHalves_of_hom_rotated g
  intro j
  simp only [hg]
  have := hi (j + i) (mem_univ _)
  rwa [sub_add_eq_add_sub, add_right_comm j 1 i, neg_add_eq_sub, add_comm 1 i]

/-- Bipartite graphs (more generally, `2`-colourable graphs) are never dense on halves. -/
theorem not_denseOnHalves_of_colorable_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Colorable 2) : ¬ DenseOnHalves G := by
  obtain ⟨c⟩ := hG
  let φ : (⊤ : SimpleGraph (Fin 2)) →g cycleGraph 5 :=
    ⟨fun x => Fin.castLE (by norm_num) x, by decide⟩
  exact not_denseOnHalves_of_hom_cycleGraph (φ.comp c)

/-- **Corollary.** A counterexample to Erdős Problem 128 admits no homomorphism to `C₅`. -/
theorem statement_of_hom_cycleGraph_case :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), DenseOnHalves G → IsEmpty (G →g cycleGraph 5) :=
  fun _ _ _ hG => ⟨fun f => not_denseOnHalves_of_hom_cycleGraph f hG⟩

end Erdos128
