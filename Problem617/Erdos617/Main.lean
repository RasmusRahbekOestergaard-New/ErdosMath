import Erdos617.Big
import Erdos617.Brooks

/-!
# Erdős Problem 617, r = 6

Every 6-colouring of the edges of `K₃₇` has seven vertices whose induced `K₇` misses a colour
(Sneiderman, Theorem 1.1).

The proof uses one classical input, the special case of **Brooks's theorem** that a graph on 37
vertices with maximum degree at most six and no `K₇` has an independent set of size seven
(Brooks: such a graph is 6-colourable, and some colour class has at least ⌈37/6⌉ = 7 vertices).
It is stated as `BrooksSix` and proved as `brooksSix` from the Brooks proof vendored in
`Erdos617.Brooks`, so `statement_six` is unconditional.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

/-- Brooks's theorem, the case needed here: a `K₇`-free graph on 37 vertices with maximum degree at
most six has an independent set of size seven. -/
def BrooksSix : Prop :=
  ∀ (G : SimpleGraph (Fin 37)) [DecidableRel G.Adj], G.CliqueFree 7 → (∀ v, G.degree v ≤ 6) →
    ∃ s : Finset (Fin 37), s.card = 7 ∧ G.IsIndepSet (s : Set (Fin 37))

/-- The statement of Erdős Problem 617 for `r` colours. -/
def Statement (r : ℕ) : Prop :=
  ∀ χ : Sym2 (Fin (r ^ 2 + 1)) → Fin r, ∃ S : Finset (Fin (r ^ 2 + 1)), S.card = r + 1 ∧
    ∃ c : Fin r, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ s(x, y) ≠ c

/-- The graph of colour `c`. -/
def colourGraph {n k : ℕ} (χ : Sym2 (Fin n) → Fin k) (c : Fin k) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ χ s(x, y) = c
  symm := ⟨fun x y (h : x ≠ y ∧ χ s(x, y) = c) =>
    (⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩ : y ≠ x ∧ χ s(y, x) = c)⟩
  loopless := ⟨fun x (h : x ≠ x ∧ χ s(x, x) = c) => h.1 rfl⟩

lemma colourGraph_adj {n k : ℕ} (χ : Sym2 (Fin n) → Fin k) (c : Fin k) (x y : Fin n) :
    (colourGraph χ c).Adj x y ↔ x ≠ y ∧ χ s(x, y) = c := Iff.rfl

instance {n k : ℕ} (χ : Sym2 (Fin n) → Fin k) (c : Fin k) :
    DecidableRel (colourGraph χ c).Adj :=
  fun x y => decidable_of_iff _ (colourGraph_adj χ c x y).symm

section colouring

variable {n k : ℕ} (χ : Sym2 (Fin n) → Fin k)

/-- The colour degrees of `x` into `W` add up to the number of other vertices of `W`. -/
lemma sum_dg_colours (x : Fin n) (W : Finset (Fin n)) :
    ∑ c : Fin k, dg (colourGraph χ c) x W = (W.erase x).card := by
  unfold dg
  rw [Finset.sum_comm]
  have h : ∀ y ∈ W, (∑ c : Fin k, if (colourGraph χ c).Adj x y then 1 else 0)
      = if x ≠ y then 1 else 0 := by
    intro y _
    by_cases hxy : x = y
    · simp [colourGraph_adj, hxy]
    · simp [colourGraph_adj, hxy]
  rw [Finset.sum_congr rfl h, ← Finset.card_filter, Finset.filter_ne]

lemma sum_P_colours (W : Finset (Fin n)) :
    ∑ c : Fin k, P (colourGraph χ c) W = W.card * (W.card - 1) := by
  unfold P cr
  rw [Finset.sum_comm]
  calc ∑ x ∈ W, ∑ c : Fin k, dg (colourGraph χ c) x W = ∑ _x ∈ W, (W.card - 1) := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [sum_dg_colours, Finset.card_erase_of_mem hx]
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

end colouring

/-- The least colour class: admissible, independence number at most six, at most 111 edges.
Such a graph on 37 vertices does not exist (given Brooks's theorem). -/
lemma least_colour (hB : BrooksSix) (G : SimpleGraph (Fin 37)) [DecidableRel G.Adj]
    (hA : Adm G univ) (hαG : AlphaLe G univ 6) (hc : P G univ ≤ 222) : False := by
  obtain ⟨v, -, hmin⟩ := exists_mindeg (G := G) (W := univ) Finset.univ_nonempty
  have hmin' : ∀ x ∈ (univ : Finset (Fin 37)), dg G v univ ≤ dg G x univ := hmin
  by_cases hd5 : dg G v univ ≤ 5
  · -- the non-neighbourhood of `v` contradicts the 31-vertex bound
    have hv := Finset.mem_univ v
    have hUα : AlphaLe G (nn G v univ) 5 := alpha_nn hv hαG
    have hUA : Adm G (nn G v univ) := hA.mono (nn_subset v univ)
    have hUc : (nn G v univ).card = 36 - dg G v univ := by
      have := card_split (G := G) hv; rw [Finset.card_univ, Fintype.card_fin] at this; omega
    have hacc := accounting (G := G) hv hmin'
    obtain ⟨S, hSU, hSc, hS⟩ := exists_subset_avg (G := G) (nn G v univ) 31 (by omega)
    have hT := T31 (hUA.mono hSU) hSc (hUα.mono hSU)
    rw [hUc] at hS
    generalize dg G v univ = d at hacc hd5 hS
    interval_cases d <;> simp at hacc hS <;> omega
  · -- otherwise the colour graph is 6-regular, and Brooks's theorem applies
    have hdeg : ∀ x, dg G x univ ≤ 6 := by
      intro x
      have hsum := Finset.add_sum_erase (univ : Finset (Fin 37)) (fun y => dg G y univ)
        (Finset.mem_univ x)
      have hrest : 6 * 36 ≤ ∑ y ∈ (univ : Finset (Fin 37)).erase x, dg G y univ := by
        calc 6 * 36 = ∑ _y ∈ (univ : Finset (Fin 37)).erase x, 6 := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
          _ ≤ _ := Finset.sum_le_sum (fun y _ => by have := hmin y (Finset.mem_univ y); omega)
      have : P G univ = ∑ y ∈ (univ : Finset (Fin 37)), dg G y univ := rfl
      omega
    have hfree : G.CliqueFree 7 := by
      intro s hs
      rw [SimpleGraph.isNClique_iff] at hs
      have hq : Clq G s := fun x hx y hy hxy => hs.1 hx hy hxy
      have := hA s (Finset.subset_univ _) hs.2
      rw [P_of_clq hq, hs.2] at this
      omega
    have hdegG : ∀ x, G.degree x ≤ 6 := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
        ← dg_eq_card]
      exact hdeg x
    obtain ⟨s, hsc, hsI⟩ := hB G hfree hdegG
    have hI : Indep G s := fun x hx y hy hxy => hsI hx hy hxy
    have := hαG s (Finset.subset_univ _) hI
    omega


/-- **Erdős Problem 617 for six colours**, assuming the needed case of Brooks's theorem. -/
theorem erdos617_six_of_brooks (hB : BrooksSix) (χ : Sym2 (Fin 37) → Fin 6) :
    ∃ S : Finset (Fin 37), S.card = 7 ∧ ∃ c : Fin 6, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ s(x, y) ≠ c := by
  by_contra hno
  push Not at hno
  -- independence number at most six in every colour
  have hα : ∀ c, AlphaLe (colourGraph χ c) univ 6 := by
    intro c S _ hI
    by_contra h
    obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (s := S) (n := 7) (by omega)
    obtain ⟨x, hx, y, hy, hxy, hc⟩ := hno T hTc c
    exact hI x (hTS hx) y (hTS hy) hxy ((colourGraph_adj χ c x y).mpr ⟨hxy, hc⟩)
  -- every colour class is admissible
  have hAdm : ∀ c, Adm (colourGraph χ c) univ := by
    intro c S _ hSc
    have hsum := sum_P_colours χ S
    rw [hSc] at hsum
    have hge : ∀ c' ∈ (univ : Finset (Fin 6)).erase c, 2 ≤ P (colourGraph χ c') S := by
      intro c' _
      obtain ⟨x, hx, y, hy, hxy, hc⟩ := hno S hSc c'
      have hpair : ({x, y} : Finset (Fin 37)) ⊆ S := Finset.insert_subset hx
        (Finset.singleton_subset_iff.mpr hy)
      have h1 := Finset.sum_le_sum_of_subset (f := fun z => dg (colourGraph χ c') z S) hpair
      rw [Finset.sum_insert (by simpa using hxy), Finset.sum_singleton] at h1
      have hadj : (colourGraph χ c').Adj x y := (colourGraph_adj χ c' x y).mpr ⟨hxy, hc⟩
      have h2 := dg_pos_of_adj (G := colourGraph χ c') hy hadj
      have h3 := dg_pos_of_adj (G := colourGraph χ c') hx hadj.symm
      rw [P_eq_sum]; omega
    have h4 : 2 * 5 ≤ ∑ c' ∈ (univ : Finset (Fin 6)).erase c, P (colourGraph χ c') S := by
      calc 2 * 5 = ∑ _c' ∈ (univ : Finset (Fin 6)).erase c, 2 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
        _ ≤ _ := Finset.sum_le_sum hge
    have h5 := Finset.add_sum_erase (univ : Finset (Fin 6))
      (fun c' => P (colourGraph χ c') S) (Finset.mem_univ c)
    omega
  -- a least colour
  obtain ⟨c, hc⟩ : ∃ c, P (colourGraph χ c) univ ≤ 222 := by
    by_contra h
    push Not at h
    have hsum := sum_P_colours (k := 6) χ (univ : Finset (Fin 37))
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have : ∑ _c : Fin 6, 223 ≤ ∑ c : Fin 6, P (colourGraph χ c) univ :=
      Finset.sum_le_sum (fun c _ => h c)
    simp at this; omega
  exact least_colour hB (colourGraph χ c) (hAdm c) (hα c) hc

/-- Erdős Problem 617 holds for `r = 6`, given the case of Brooks's theorem stated above. -/
theorem statement_six_of_brooks (hB : BrooksSix) : Statement 6 := erdos617_six_of_brooks hB

/-- The needed case of Brooks's theorem, from the vendored proof in `Erdos617.Brooks`. -/
theorem brooksSix : BrooksSix := by
  intro G _ hfree hdeg
  have hcol : G.Colorable 6 :=
    SimpleGraph.colorable_of_forall_degree_le_of_cliqueFree (by norm_num) hdeg hfree
  obtain ⟨s, hs⟩ := SimpleGraph.exists_isNIndepSet_of_colorable (n := 7) hcol (by simp)
  exact ⟨s, hs.card_eq, hs.isIndepSet⟩

/-- **Erdős Problem 617 for six colours**: every 6-colouring of the edges of `K₃₇` has seven
vertices whose `K₇` misses a colour. -/
theorem erdos617_six (χ : Sym2 (Fin 37) → Fin 6) :
    ∃ S : Finset (Fin 37), S.card = 7 ∧ ∃ c : Fin 6, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ s(x, y) ≠ c :=
  erdos617_six_of_brooks brooksSix χ

/-- Erdős Problem 617 holds for `r = 6`. -/
theorem statement_six : Statement 6 := statement_six_of_brooks brooksSix

end Erdos617
