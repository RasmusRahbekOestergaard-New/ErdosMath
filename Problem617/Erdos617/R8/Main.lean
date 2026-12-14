import Erdos617.Main
import Erdos617.R8.P23

/-!
# Erdős Problem 617, r = 8

Every 8-colouring of the edges of `K₆₅` has nine vertices whose `K₉` misses a colour
(Sneiderman's theorem for eight colours), assuming one finite claim that Sneiderman settles by
computer: the minimum-degree-eight branch of the 24-vertex floor `P₃(24) ≥ 106`, stated as
`H24d8`. Every other step is proved here, including the 23-vertex floor (`floor23`), which in
Sneiderman's write-up is a human proof via the Kang–Pikhurko bound and which here needs no
outside input. Brooks's theorem comes from the vendored proof in `Erdos617.Brooks`.

## Outline

Take a least colour `G`: at most 260 edges, independence number at most eight, every nine-set
spans at most 29 of its edges (`Cap9`), and on every vertex set the other seven colours each
satisfy Turán's bound (`Dens`). If the minimum degree is eight, `G` is 8-regular and Brooks's
theorem gives an independent nine-set. Otherwise a vertex `v` of degree `d ≤ 7` has `64 - d`
non-neighbours `U` with independence number at most seven and at most `260 - d(d+1)/2` edges.
Peel `K₈`s from `U`: each costs 28 edges and lowers the independence number by one. While no
`K₈` is left at levels seven down to four, the floor tables (`holds_row4` to `holds_row7`)
exceed the budget; at levels three and two the ladder (`empty3`, `empty2`) excludes the set,
and at level one a nine-clique violates the cap.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Erdos617.R8

open Erdos617

/-- **The finite hypothesis.** The minimum-degree-eight branch of Sneiderman's 24-vertex floor:
no 24-vertex graph has independence number at most three, no `K₈`, at most 29 edges on every
nine vertices, minimum degree at least eight and at most 105 edges. (Minimum degree at least
eight with at most 105 edges forces minimum degree exactly eight.) Sneiderman reduces this to
861 SAT instances refuted by checked LRAT proofs. -/
def H24d8 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V),
    W.card = 24 → AlphaLe G W 3 → ¬ HasK8 G W → Cap9 G W → (∀ x ∈ W, 8 ≤ dg G x W) →
    P G W ≤ 210 → False

/-- **The 24-vertex floor** `P₃(24) ≥ 106`, from `H24d8`. Minimum degree at most seven would
leave sixteen non-neighbours of independence number two, which `empty2` excludes. -/
theorem floor24 (H : H24d8) {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (W : Finset V) (hW : Fam G 3 W) (hc : W.card = 24) : 212 ≤ P G W := by
  by_contra hlt
  rw [not_le] at hlt
  have hmin := dg_ge_of_empty (a := 2) (n := 16) empty2 hW
  rw [hc] at hmin
  obtain ⟨hCap, -, hα, hK⟩ := hW
  obtain ⟨k, hk⟩ := P_even (G := G) W
  exact H V G W hc hα hK hCap (fun x hx => by have := hmin x hx; omega) (by omega)

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Turán's bound -/

lemma clq_of_alpha1 {W : Finset V} (h : AlphaLe G W 1) : Clq G W := by
  intro x hx y hy hxy
  by_contra hn
  have hI : Indep G {x, y} := by
    intro u hu w hw huw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact absurd rfl huw
    · exact hn
    · exact fun h => hn h.symm
    · exact absurd rfl huw
  have := h {x, y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) hI
  rw [Finset.card_pair hxy] at this; omega

lemma holds_trow1 : Holds G (fun W => AlphaLe G W 1) trow1 := by
  intro W hW
  have hP := P_of_clq (clq_of_alpha1 hW)
  by_cases hm : W.card < 66
  · have key : ∀ m < 66, trow1.getD m (some 0) = some (m * (m - 1)) := by decide
    rw [key _ hm, hP]; exact le_rfl
  · rw [getD_of_length_le (by simp [trow1]; omega)]; exact Nat.zero_le _

lemma holds_trow2 : Holds G (fun W => AlphaLe G W 2) trow2 :=
  step_sound (fun W => AlphaLe G W 1) (fun W => AlphaLe G W 2)
    (by decide : rowCheck (fun d => d * (d + 1)) trow1 trow2 (fun _ => false) = true)
    holds_trow1 (fun W hW x hx _ => alpha_nn hx hW) (fun W hW x hx hmin => accounting0 hx hmin)
    (fun W hW he => by simp at he)

lemma holds_trow3 : Holds G (fun W => AlphaLe G W 3) trow3 :=
  step_sound (fun W => AlphaLe G W 2) (fun W => AlphaLe G W 3)
    (by decide : rowCheck (fun d => d * (d + 1)) trow2 trow3 (fun _ => false) = true)
    holds_trow2 (fun W hW x hx _ => alpha_nn hx hW) (fun W hW x hx hmin => accounting0 hx hmin)
    (fun W hW he => by simp at he)

lemma holds_trow4 : Holds G (fun W => AlphaLe G W 4) trow4 :=
  step_sound (fun W => AlphaLe G W 3) (fun W => AlphaLe G W 4)
    (by decide : rowCheck (fun d => d * (d + 1)) trow3 trow4 (fun _ => false) = true)
    holds_trow3 (fun W hW x hx _ => alpha_nn hx hW) (fun W hW x hx hmin => accounting0 hx hmin)
    (fun W hW he => by simp at he)

lemma holds_trow5 : Holds G (fun W => AlphaLe G W 5) trow5 :=
  step_sound (fun W => AlphaLe G W 4) (fun W => AlphaLe G W 5)
    (by decide : rowCheck (fun d => d * (d + 1)) trow4 trow5 (fun _ => false) = true)
    holds_trow4 (fun W hW x hx _ => alpha_nn hx hW) (fun W hW x hx hmin => accounting0 hx hmin)
    (fun W hW he => by simp at he)

lemma holds_trow6 : Holds G (fun W => AlphaLe G W 6) trow6 :=
  step_sound (fun W => AlphaLe G W 5) (fun W => AlphaLe G W 6)
    (by decide : rowCheck (fun d => d * (d + 1)) trow5 trow6 (fun _ => false) = true)
    holds_trow5 (fun W hW x hx _ => alpha_nn hx hW) (fun W hW x hx hmin => accounting0 hx hmin)
    (fun W hW he => by simp at he)

lemma holds_trow7 : Holds G (fun W => AlphaLe G W 7) trow7 :=
  step_sound (fun W => AlphaLe G W 6) (fun W => AlphaLe G W 7)
    (by decide : rowCheck (fun d => d * (d + 1)) trow6 trow7 (fun _ => false) = true)
    holds_trow6 (fun W hW x hx _ => alpha_nn hx hW) (fun W hW x hx hmin => accounting0 hx hmin)
    (fun W hW he => by simp at he)

lemma holds_trow8 : Holds G (fun W => AlphaLe G W 8) trow8 :=
  step_sound (fun W => AlphaLe G W 7) (fun W => AlphaLe G W 8)
    (by decide : rowCheck (fun d => d * (d + 1)) trow7 trow8 (fun _ => false) = true)
    holds_trow7 (fun W hW x hx _ => alpha_nn hx hW) (fun W hW x hx hmin => accounting0 hx hmin)
    (fun W hW he => by simp at he)

/-- Turán's bound for independence number eight, as used in `Dens`. -/
lemma turan8 {W : Finset V} (h : AlphaLe G W 8) : t8 W.card ≤ P G W := by
  have h' := holds_trow8 W h
  unfold t8
  cases e : trow8.getD W.card (some 0) with
  | none => rw [e] at h'; exact h'.elim
  | some b => rw [e] at h'; exact h'

/-! ### Peeling eight-cliques -/

variable (G) in
/-- No subset of `W0` with independence number at most `k` has `n` vertices and at most `b`
doubled edges. -/
def Good (W0 : Finset V) (k n b : ℕ) : Prop :=
  ∀ R ⊆ W0, AlphaLe G R k → R.card = n → P G R ≤ b → False

section chain

variable {W0 : Finset V} (hCap : Cap9 G W0) (hDen : Dens G W0)

include hCap hDen in
lemma good_step {k n b : ℕ} (hk : k ≤ 6)
    (hfl : ∀ R ⊆ W0, Fam G (k + 1) R → R.card = n → P G R ≤ b → False)
    (hnext : Good G W0 k (n - 8) (b - 56)) : Good G W0 (k + 1) n b := by
  intro R hR hα hn hP
  by_cases hK : HasK8 G R
  · obtain ⟨B, hBR, hBc, hq⟩ := hK
    have h1 := peel8_alpha (hCap.mono hR) hα hk hBR hBc hq
    have h2 := peel8_P hBR hBc hq
    have h3 := peel8_card hBR hBc
    exact hnext (R \ B) (Finset.sdiff_subset.trans hR) h1 (by omega) (by omega)
  · exact hfl R hR ⟨hCap.mono hR, hDen.mono hR, hα, hK⟩ hn hP

include hCap in
lemma good1 {n b : ℕ} (hn : 9 ≤ n) : Good G W0 1 n b := by
  intro R hR hα hc _
  exact hCap.not_clq9 hR (by omega) (clq_of_alpha1 hα)

include hCap hDen in
lemma good2 {n b : ℕ} (hn : 17 ≤ n) : Good G W0 2 n b :=
  good_step hCap hDen (k := 1) (by norm_num) (fun R _ hF hc _ => empty2 R hF (by omega))
    (good1 hCap (by omega))

include hCap hDen in
lemma good3 {n b : ℕ} (hn : 25 ≤ n) : Good G W0 3 n b :=
  good_step hCap hDen (k := 2) (by norm_num) (fun R _ hF hc _ => empty3 R hF (by omega))
    (good2 hCap hDen (by omega))

lemma floor_of_holds {k n b : ℕ} {t : List (Option ℕ)} (h : Holds G (Fam G k) t)
    (ht : b < (t.getD n (some 0)).getD (b + 1)) :
    ∀ R ⊆ W0, Fam G k R → R.card = n → P G R ≤ b → False := by
  intro R _ hF hn hP
  have h' := h R hF
  rw [hn] at h'
  cases e : t.getD n (some 0) with
  | none => rw [e] at h'; exact h'
  | some c =>
    rw [e] at h' ht
    simp only [Ok] at h'
    simp only [Option.getD_some] at ht
    omega

variable (E2 : ∀ W : Finset V, Fam G 2 W → 16 ≤ W.card → False)
  (E3 : ∀ W : Finset V, Fam G 3 W → 25 ≤ W.card → False)
  (E4 : ∀ W : Finset V, Fam G 4 W → 36 ≤ W.card → False)
  (F23 : ∀ W : Finset V, Fam G 3 W → W.card = 23 → 182 ≤ P G W)
  (F24 : ∀ W : Finset V, Fam G 3 W → W.card = 24 → 212 ≤ P G W)

include hCap hDen E2 E3 E4 F23 F24 in
/-- The non-neighbourhood of a vertex of degree `d ≤ 7` in the least colour is impossible. -/
lemma good7 {d : ℕ} (hd : d ≤ 7) : Good G W0 7 (64 - d) (520 - d * (d + 1)) := by
  have h7 : ∀ {n b : ℕ}, b < (row7.getD n (some 0)).getD (b + 1) →
      ∀ R ⊆ W0, Fam G 7 R → R.card = n → P G R ≤ b → False :=
    fun ht => floor_of_holds (holds_row7 E2 E3 E4 F23 F24) ht
  have h6 : ∀ {n b : ℕ}, b < (row6.getD n (some 0)).getD (b + 1) →
      ∀ R ⊆ W0, Fam G 6 R → R.card = n → P G R ≤ b → False :=
    fun ht => floor_of_holds (holds_row6 E2 E3 E4 F23 F24) ht
  have h5 : ∀ {n b : ℕ}, b < (row5.getD n (some 0)).getD (b + 1) →
      ∀ R ⊆ W0, Fam G 5 R → R.card = n → P G R ≤ b → False :=
    fun ht => floor_of_holds (holds_row5 E2 E3 E4 F23 F24) ht
  have h4 : ∀ {n b : ℕ}, b < (row4.getD n (some 0)).getD (b + 1) →
      ∀ R ⊆ W0, Fam G 4 R → R.card = n → P G R ≤ b → False :=
    fun ht => floor_of_holds (holds_row4 E2 E3 E4 F23 F24) ht
  interval_cases d <;>
  exact good_step hCap hDen (k := 6) (by norm_num) (h7 (by decide))
    (good_step hCap hDen (k := 5) (by norm_num) (h6 (by decide))
      (good_step hCap hDen (k := 4) (by norm_num) (h5 (by decide))
        (good_step hCap hDen (k := 3) (by norm_num) (h4 (by decide))
          (good3 hCap hDen (by norm_num)))))

end chain

/-! ### The least colour -/

/-- A least colour class of a counterexample on 65 vertices does not exist. -/
lemma least_colour8 (H : H24d8) (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (hCap : Cap9 G univ) (hDen : Dens G univ) (hα : AlphaLe G univ 8) (hc : P G univ ≤ 520) :
    False := by
  obtain ⟨v, -, hmin⟩ := exists_mindeg (G := G) (W := univ) Finset.univ_nonempty
  have hmin' : ∀ x ∈ (univ : Finset (Fin 65)), dg G v univ ≤ dg G x univ := hmin
  have hv := Finset.mem_univ v
  by_cases hd : dg G v univ ≤ 7
  · have hUα : AlphaLe G (nn G v univ) 7 := alpha_nn hv hα
    have hUc : (nn G v univ).card = 64 - dg G v univ := by
      have := card_split (G := G) hv; rw [Finset.card_univ, Fintype.card_fin] at this; omega
    have hacc := accounting0 (G := G) hv hmin'
    exact good7 hCap hDen empty2 empty3 empty4 floor23 (floor24 H) hd (nn G v univ)
      (Finset.subset_univ _) hUα hUc (by omega)
  · -- otherwise the colour graph is 8-regular, and Brooks's theorem applies
    have hdeg : ∀ x, dg G x univ ≤ 8 := by
      intro x
      have hsum := Finset.add_sum_erase (univ : Finset (Fin 65)) (fun y => dg G y univ)
        (Finset.mem_univ x)
      have hrest : 8 * 64 ≤ ∑ y ∈ (univ : Finset (Fin 65)).erase x, dg G y univ := by
        calc 8 * 64 = ∑ _y ∈ (univ : Finset (Fin 65)).erase x, 8 := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
          _ ≤ _ := Finset.sum_le_sum (fun y _ => by have := hmin y (Finset.mem_univ y); omega)
      have : P G univ = ∑ y ∈ (univ : Finset (Fin 65)), dg G y univ := rfl
      omega
    have hfree : G.CliqueFree 9 := by
      intro s hs
      rw [SimpleGraph.isNClique_iff] at hs
      have hq : Clq G s := fun x hx y hy hxy => hs.1 hx hy hxy
      exact hCap.not_clq9 (Finset.subset_univ _) (by rw [hs.2]) hq
    have hdegG : ∀ x, G.degree x ≤ 8 := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
        ← dg_eq_card]
      exact hdeg x
    have hcol : G.Colorable 8 :=
      SimpleGraph.colorable_of_forall_degree_le_of_cliqueFree (by norm_num) hdegG hfree
    obtain ⟨s, hs⟩ := SimpleGraph.exists_isNIndepSet_of_colorable (n := 9) hcol (by simp)
    have hI : Indep G s := fun x hx y hy hxy => hs.isIndepSet hx hy hxy
    have := hα s (Finset.subset_univ _) hI
    rw [hs.card_eq] at this
    omega

/-- **Erdős Problem 617 for eight colours**, assuming the finite claim `H24d8`. -/
theorem erdos617_eight_of (H : H24d8) (χ : Sym2 (Fin 65) → Fin 8) :
    ∃ S : Finset (Fin 65), S.card = 9 ∧ ∃ c : Fin 8, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ s(x, y) ≠ c := by
  by_contra hno
  push Not at hno
  -- independence number at most eight in every colour
  have hα : ∀ c, AlphaLe (colourGraph χ c) univ 8 := by
    intro c S _ hI
    by_contra h
    obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (s := S) (n := 9) (by omega)
    obtain ⟨x, hx, y, hy, hxy, hc⟩ := hno T hTc c
    exact hI x (hTS hx) y (hTS hy) hxy ((colourGraph_adj χ c x y).mpr ⟨hxy, hc⟩)
  -- the nine-set cap
  have hCap : ∀ c, Cap9 (colourGraph χ c) univ := by
    intro c S _ hSc
    have hsum := sum_P_colours χ S
    rw [hSc] at hsum
    have hge : ∀ c' ∈ (univ : Finset (Fin 8)).erase c, 2 ≤ P (colourGraph χ c') S := by
      intro c' _
      obtain ⟨x, hx, y, hy, hxy, hc⟩ := hno S hSc c'
      have hpair : ({x, y} : Finset (Fin 65)) ⊆ S := Finset.insert_subset hx
        (Finset.singleton_subset_iff.mpr hy)
      have h1 := Finset.sum_le_sum_of_subset (f := fun z => dg (colourGraph χ c') z S) hpair
      rw [Finset.sum_insert (by simpa using hxy), Finset.sum_singleton] at h1
      have hadj : (colourGraph χ c').Adj x y := (colourGraph_adj χ c' x y).mpr ⟨hxy, hc⟩
      have h2 := dg_pos_of_adj (G := colourGraph χ c') hy hadj
      have h3 := dg_pos_of_adj (G := colourGraph χ c') hx hadj.symm
      rw [P_eq_sum]; omega
    have h4 : 2 * 7 ≤ ∑ c' ∈ (univ : Finset (Fin 8)).erase c, P (colourGraph χ c') S := by
      calc 2 * 7 = ∑ _c' ∈ (univ : Finset (Fin 8)).erase c, 2 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
        _ ≤ _ := Finset.sum_le_sum hge
    have h5 := Finset.add_sum_erase (univ : Finset (Fin 8))
      (fun c' => P (colourGraph χ c') S) (Finset.mem_univ c)
    omega
  -- the other seven colours obey Turán's bound
  have hDen : ∀ c, Dens (colourGraph χ c) univ := by
    intro c S _
    have hsum := sum_P_colours χ S
    have hge : ∀ c' ∈ (univ : Finset (Fin 8)).erase c, t8 S.card ≤ P (colourGraph χ c') S :=
      fun c' _ => turan8 ((hα c').mono (Finset.subset_univ S))
    have h4 : t8 S.card * 7 ≤ ∑ c' ∈ (univ : Finset (Fin 8)).erase c, P (colourGraph χ c') S := by
      calc t8 S.card * 7 = ∑ _c' ∈ (univ : Finset (Fin 8)).erase c, t8 S.card := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _)]
            simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum hge
    have h5 := Finset.add_sum_erase (univ : Finset (Fin 8))
      (fun c' => P (colourGraph χ c') S) (Finset.mem_univ c)
    omega
  -- a least colour
  obtain ⟨c, hc⟩ : ∃ c, P (colourGraph χ c) univ ≤ 520 := by
    by_contra h
    push Not at h
    have hsum := sum_P_colours (k := 8) χ (univ : Finset (Fin 65))
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have : ∑ _c : Fin 8, 521 ≤ ∑ c : Fin 8, P (colourGraph χ c) univ :=
      Finset.sum_le_sum (fun c _ => h c)
    simp at this; omega
  exact least_colour8 H (colourGraph χ c) (hCap c) (hDen c) (hα c) hc

/-- Erdős Problem 617 holds for `r = 8`, given the finite claim `H24d8`. -/
theorem statement_eight_of (H : H24d8) : Statement 8 := erdos617_eight_of H

end Erdos617.R8
