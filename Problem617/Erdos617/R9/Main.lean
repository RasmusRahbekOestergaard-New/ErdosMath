import Erdos617.Main
import Erdos617.R9.Ladder

/-!
# Erdős Problem 617, r = 9

Every 9-colouring of the edges of `K₈₂` has ten vertices whose `K₁₀` misses a colour
(Sneiderman's theorem for nine colours), assuming two finite claims that Sneiderman settles by
computer, stated as `H26` and `H27`:

* `H26`: the minimum-degree ≥ 8 part of the 26-vertex floor `P₃(26) ≥ 121`;
* `H27`: the minimum-degree ≥ 9 part of the emptiness of `𝒫₃(27)`.

Both are stated for the family `Fam 3` (ten-set cap, colour density, independence number at
most three, no `K₉`), which is the family in which Sneiderman proves them. Everything else is
proved here: the lower-degree branches of both claims (via the ladder), the 37-vertex bridge
`P₄(37) ≥ 192`, Turán's bound, the recursion, the `K₉` peeling and Brooks's theorem.

## Outline

Take a least colour `G`: at most 369 edges, `α ≤ 9`, every ten-set spans at most 37 of its
edges, and the other eight colours satisfy Turán's bound on every vertex set. Minimum degree
nine makes `G` 9-regular, and Brooks's theorem gives an independent ten-set. Otherwise a vertex
of degree `d ≤ 8` leaves `81 - d` non-neighbours; peeling `K₉`s (36 edges each) through levels
eight to four meets the floor tables, and levels three, two and one are empty.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Erdos617.R9

open Erdos617
open Erdos617.R8 (P_add_P_compl dg_add_dg_compl accounting0)

/-- **First finite hypothesis.** No 26-vertex set of the level-3 family has minimum degree at
least eight and at most 120 edges (the degree-8 and degree-9 branches of Sneiderman's
26-vertex floor). -/
def H26 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V),
    Fam G 3 W → W.card = 26 → (∀ x ∈ W, 8 ≤ dg G x W) → P G W ≤ 240 → False

/-- **Second finite hypothesis.** No 27-vertex set of the level-3 family has minimum degree at
least nine (Sneiderman's two-row exclusion at degree nine and his regular endpoint). -/
def H27 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V),
    Fam G 3 W → W.card = 27 → (∀ x ∈ W, 9 ≤ dg G x W) → False

section floors

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The 26-vertex floor** `P₃(26) ≥ 121`. -/
theorem floor26 (H : H26) (W : Finset V) (hW : Fam G 3 W) (hc : W.card = 26) :
    242 ≤ P G W := by
  by_contra hlt
  rw [not_le] at hlt
  have hmin := dg_ge_of_empty (a := 2) (n := 18) empty2 hW
  rw [hc] at hmin
  obtain ⟨k, hk⟩ := P_even (G := G) W
  exact H V G W hW hc (fun x hx => by have := hmin x hx; omega) (by omega)

/-- **The 27-vertex emptiness** `𝒫₃(27) = ∅`. -/
theorem floor27 (H : H27) (W : Finset V) (hW : Fam G 3 W) (hc : W.card = 27) : False := by
  have hmin := dg_ge_of_empty (a := 2) (n := 18) empty2 hW
  rw [hc] at hmin
  exact H V G W hW hc (fun x hx => by have := hmin x hx; omega)

theorem empty3' (H : H27) (W : Finset V) (hW : Fam G 3 W) (hc : 27 ≤ W.card) : False := by
  rcases Nat.eq_or_lt_of_le hc with h | h
  · exact floor27 H W hW h.symm
  · exact empty3 W hW (by omega)

lemma t9_11 : t9 11 = 4 := by decide

/-- **The bridge** `P₄(37) ≥ 192` (Sneiderman, Lemma 9.1). -/
theorem bridge37 (H26' : H26) (H27' : H27) (W : Finset V) (hW : Fam G 4 W) (hc : W.card = 37) :
    384 ≤ P G W := by
  by_contra hlt
  rw [not_le] at hlt
  have hmin := dg_ge_of_empty (a := 3) (n := 27) (empty3' H27') hW
  rw [hc] at hmin
  have hmin' : ∀ x ∈ W, 10 ≤ dg G x W := fun x hx => by have := hmin x hx; omega
  obtain ⟨v, hv, hdv⟩ : ∃ v ∈ W, dg G v W = 10 := by
    by_contra hno
    have h11 : ∀ x ∈ W, 11 ≤ dg G x W := fun x hx => by
      have := hmin' x hx
      by_contra h
      exact hno ⟨x, hx, by omega⟩
    have := P_ge_of_dg h11
    omega
  have hsplit := card_split (G := G) hv
  have hBc : (nn G v W).card = 26 := by omega
  have hAc : (nb G v W).card = 10 := by rw [card_nb, hdv]
  have hAW := nb_subset (G := G) v W
  -- the non-neighbourhood is a 26-vertex member of the level-3 family
  have hB := floor26 H26' _ (fam_nn hW hv) hBc
  -- the density on `{v} ∪ A`
  have hvA := v_not_mem_nb (G := G) v W
  have hD := hW.2.1 _ (Finset.insert_subset hv hAW)
  rw [Finset.card_insert_of_notMem hvA, hAc, t9_11, P_insert hvA] at hD
  have hdvA : dg G v (nb G v W) = 10 := by
    rw [dg_eq_card_of_clq (fun x hx => (mem_nb.mp hx).2), hAc]
  rw [hdvA] at hD
  have hcA := P_add_P_compl (G := G) (nb G v W)
  rw [hAc] at hcA
  -- each `a ∈ A` has at least as many neighbours in `B` as non-neighbours in `A`
  have hper : ∀ x ∈ nb G v W, dg Gᶜ x (nb G v W) ≤ dg G x (nn G v W) := by
    intro x hx
    have h1 := dg_split hv hx
    have h2 := dg_add_dg_compl (G := G) hx
    have h3 := hmin' x (hAW hx)
    rw [hAc] at h2
    omega
  have hcr : P Gᶜ (nb G v W) ≤ cr G (nb G v W) (nn G v W) := by
    rw [P_eq_sum]; unfold cr; exact Finset.sum_le_sum hper
  have hPW := P_split (G := G) hv
  omega

end floors

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Turán's bound -/

lemma holds_trow1 : Holds G (fun W => AlphaLe G W 1) trow1 := by
  intro W hW
  have hP := P_of_clq (clq_of_alpha1 hW)
  by_cases hm : W.card < 83
  · have key : ∀ m < 83, trow1.getD m (some 0) = some (m * (m - 1)) := by decide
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

lemma holds_trow9 : Holds G (fun W => AlphaLe G W 9) trow9 :=
  step_sound (fun W => AlphaLe G W 8) (fun W => AlphaLe G W 9)
    (by decide : rowCheck (fun d => d * (d + 1)) trow8 trow9 (fun _ => false) = true)
    holds_trow8 (fun W hW x hx _ => alpha_nn hx hW) (fun W hW x hx hmin => accounting0 hx hmin)
    (fun W hW he => by simp at he)

/-- Turán's bound for independence number nine, as used in `Dens`. -/
lemma turan9 {W : Finset V} (h : AlphaLe G W 9) : t9 W.card ≤ P G W := by
  have h' := holds_trow9 W h
  unfold t9
  cases e : trow9.getD W.card (some 0) with
  | none => rw [e] at h'; exact h'.elim
  | some b => rw [e] at h'; exact h'

/-! ### Peeling nine-cliques -/

variable (G) in
/-- No subset of `W0` with independence number at most `k` has `n` vertices and at most `b`
doubled edges. -/
def Good (W0 : Finset V) (k n b : ℕ) : Prop :=
  ∀ R ⊆ W0, AlphaLe G R k → R.card = n → P G R ≤ b → False

section chain

variable {W0 : Finset V} (hCap : Cap10 G W0) (hDen : Dens G W0)

include hCap hDen in
lemma good_step {k n b : ℕ} (hk : k ≤ 7)
    (hfl : ∀ R ⊆ W0, Fam G (k + 1) R → R.card = n → P G R ≤ b → False)
    (hnext : Good G W0 k (n - 9) (b - 72)) : Good G W0 (k + 1) n b := by
  intro R hR hα hn hP
  by_cases hK : HasK9 G R
  · obtain ⟨B, hBR, hBc, hq⟩ := hK
    have h1 := peel9_alpha (hCap.mono hR) hα hk hBR hBc hq
    have h2 := peel9_P hBR hBc hq
    have h3 := peel9_card hBR hBc
    exact hnext (R \ B) (Finset.sdiff_subset.trans hR) h1 (by omega) (by omega)
  · exact hfl R hR ⟨hCap.mono hR, hDen.mono hR, hα, hK⟩ hn hP

include hCap in
lemma good1 {n b : ℕ} (hn : 10 ≤ n) : Good G W0 1 n b := by
  intro R hR hα hc _
  exact hCap.not_clq10 hR (by omega) (clq_of_alpha1 hα)

include hCap hDen in
lemma good2 {n b : ℕ} (hn : 19 ≤ n) : Good G W0 2 n b :=
  good_step hCap hDen (k := 1) (by norm_num) (fun R _ hF hc _ => empty2 R hF (by omega))
    (good1 hCap (by omega))

include hCap hDen in
lemma good3 {n b : ℕ} (hn : 28 ≤ n) : Good G W0 3 n b :=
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

variable (E2 : ∀ W : Finset V, Fam G 2 W → 18 ≤ W.card → False)
  (E3 : ∀ W : Finset V, Fam G 3 W → 28 ≤ W.card → False)
  (F26 : ∀ W : Finset V, Fam G 3 W → W.card = 26 → 242 ≤ P G W)
  (F27 : ∀ W : Finset V, Fam G 3 W → W.card = 27 → False)
  (F37 : ∀ W : Finset V, Fam G 4 W → W.card = 37 → 384 ≤ P G W)

include hCap hDen E2 E3 F26 F27 F37 in
/-- The non-neighbourhood of a vertex of degree `d ≤ 8` in the least colour is impossible. -/
lemma good8 {d : ℕ} (hd : d ≤ 8) : Good G W0 8 (81 - d) (738 - d * (d + 1)) := by
  have h8 : ∀ {n b : ℕ}, b < (row8.getD n (some 0)).getD (b + 1) →
      ∀ R ⊆ W0, Fam G 8 R → R.card = n → P G R ≤ b → False :=
    fun ht => floor_of_holds (holds_row8 E2 E3 F26 F27 F37) ht
  have h7 : ∀ {n b : ℕ}, b < (row7.getD n (some 0)).getD (b + 1) →
      ∀ R ⊆ W0, Fam G 7 R → R.card = n → P G R ≤ b → False :=
    fun ht => floor_of_holds (holds_row7 E2 E3 F26 F27 F37) ht
  have h6 : ∀ {n b : ℕ}, b < (row6.getD n (some 0)).getD (b + 1) →
      ∀ R ⊆ W0, Fam G 6 R → R.card = n → P G R ≤ b → False :=
    fun ht => floor_of_holds (holds_row6 E2 E3 F26 F27 F37) ht
  have h5 : ∀ {n b : ℕ}, b < (row5.getD n (some 0)).getD (b + 1) →
      ∀ R ⊆ W0, Fam G 5 R → R.card = n → P G R ≤ b → False :=
    fun ht => floor_of_holds (holds_row5 E2 E3 F26 F27 F37) ht
  have h4 : ∀ {n b : ℕ}, b < (row4.getD n (some 0)).getD (b + 1) →
      ∀ R ⊆ W0, Fam G 4 R → R.card = n → P G R ≤ b → False :=
    fun ht => floor_of_holds (holds_row4 E2 E3 F26 F27 F37) ht
  interval_cases d <;>
  exact good_step hCap hDen (k := 7) (by norm_num) (h8 (by decide))
    (good_step hCap hDen (k := 6) (by norm_num) (h7 (by decide))
      (good_step hCap hDen (k := 5) (by norm_num) (h6 (by decide))
        (good_step hCap hDen (k := 4) (by norm_num) (h5 (by decide))
          (good_step hCap hDen (k := 3) (by norm_num) (h4 (by decide))
            (good3 hCap hDen (by norm_num))))))

end chain

/-! ### The least colour -/

/-- A least colour class of a counterexample on 82 vertices does not exist. -/
lemma least_colour9 (H26' : H26) (H27' : H27) (G : SimpleGraph (Fin 82)) [DecidableRel G.Adj]
    (hCap : Cap10 G univ) (hDen : Dens G univ) (hα : AlphaLe G univ 9) (hc : P G univ ≤ 738) :
    False := by
  obtain ⟨v, -, hmin⟩ := exists_mindeg (G := G) (W := univ) Finset.univ_nonempty
  have hmin' : ∀ x ∈ (univ : Finset (Fin 82)), dg G v univ ≤ dg G x univ := hmin
  have hv := Finset.mem_univ v
  by_cases hd : dg G v univ ≤ 8
  · have hUα : AlphaLe G (nn G v univ) 8 := alpha_nn hv hα
    have hUc : (nn G v univ).card = 81 - dg G v univ := by
      have := card_split (G := G) hv; rw [Finset.card_univ, Fintype.card_fin] at this; omega
    have hacc := accounting0 (G := G) hv hmin'
    exact good8 hCap hDen empty2 empty3 (floor26 H26') (floor27 H27') (bridge37 H26' H27') hd
      (nn G v univ) (Finset.subset_univ _) hUα hUc (by omega)
  · -- otherwise the colour graph is 9-regular, and Brooks's theorem applies
    have hdeg : ∀ x, dg G x univ ≤ 9 := by
      intro x
      have hsum := Finset.add_sum_erase (univ : Finset (Fin 82)) (fun y => dg G y univ)
        (Finset.mem_univ x)
      have hrest : 9 * 81 ≤ ∑ y ∈ (univ : Finset (Fin 82)).erase x, dg G y univ := by
        calc 9 * 81 = ∑ _y ∈ (univ : Finset (Fin 82)).erase x, 9 := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
          _ ≤ _ := Finset.sum_le_sum (fun y _ => by have := hmin y (Finset.mem_univ y); omega)
      have : P G univ = ∑ y ∈ (univ : Finset (Fin 82)), dg G y univ := rfl
      omega
    have hfree : G.CliqueFree 10 := by
      intro s hs
      rw [SimpleGraph.isNClique_iff] at hs
      have hq : Clq G s := fun x hx y hy hxy => hs.1 hx hy hxy
      exact hCap.not_clq10 (Finset.subset_univ _) (by rw [hs.2]) hq
    have hdegG : ∀ x, G.degree x ≤ 9 := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
        ← dg_eq_card]
      exact hdeg x
    have hcol : G.Colorable 9 :=
      SimpleGraph.colorable_of_forall_degree_le_of_cliqueFree (by norm_num) hdegG hfree
    obtain ⟨s, hs⟩ := SimpleGraph.exists_isNIndepSet_of_colorable (n := 10) hcol (by simp)
    have hI : Indep G s := fun x hx y hy hxy => hs.isIndepSet hx hy hxy
    have := hα s (Finset.subset_univ _) hI
    rw [hs.card_eq] at this
    omega

/-- **Erdős Problem 617 for nine colours**, assuming the finite claims `H26` and `H27`. -/
theorem erdos617_nine_of (H26' : H26) (H27' : H27) (χ : Sym2 (Fin 82) → Fin 9) :
    ∃ S : Finset (Fin 82), S.card = 10 ∧ ∃ c : Fin 9, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ s(x, y) ≠ c := by
  by_contra hno
  push Not at hno
  have hα : ∀ c, AlphaLe (colourGraph χ c) univ 9 := by
    intro c S _ hI
    by_contra h
    obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (s := S) (n := 10) (by omega)
    obtain ⟨x, hx, y, hy, hxy, hc⟩ := hno T hTc c
    exact hI x (hTS hx) y (hTS hy) hxy ((colourGraph_adj χ c x y).mpr ⟨hxy, hc⟩)
  have hCap : ∀ c, Cap10 (colourGraph χ c) univ := by
    intro c S _ hSc
    have hsum := sum_P_colours χ S
    rw [hSc] at hsum
    have hge : ∀ c' ∈ (univ : Finset (Fin 9)).erase c, 2 ≤ P (colourGraph χ c') S := by
      intro c' _
      obtain ⟨x, hx, y, hy, hxy, hc⟩ := hno S hSc c'
      have hpair : ({x, y} : Finset (Fin 82)) ⊆ S := Finset.insert_subset hx
        (Finset.singleton_subset_iff.mpr hy)
      have h1 := Finset.sum_le_sum_of_subset (f := fun z => dg (colourGraph χ c') z S) hpair
      rw [Finset.sum_insert (by simpa using hxy), Finset.sum_singleton] at h1
      have hadj : (colourGraph χ c').Adj x y := (colourGraph_adj χ c' x y).mpr ⟨hxy, hc⟩
      have h2 := dg_pos_of_adj (G := colourGraph χ c') hy hadj
      have h3 := dg_pos_of_adj (G := colourGraph χ c') hx hadj.symm
      rw [P_eq_sum]; omega
    have h4 : 2 * 8 ≤ ∑ c' ∈ (univ : Finset (Fin 9)).erase c, P (colourGraph χ c') S := by
      calc 2 * 8 = ∑ _c' ∈ (univ : Finset (Fin 9)).erase c, 2 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
        _ ≤ _ := Finset.sum_le_sum hge
    have h5 := Finset.add_sum_erase (univ : Finset (Fin 9))
      (fun c' => P (colourGraph χ c') S) (Finset.mem_univ c)
    omega
  have hDen : ∀ c, Dens (colourGraph χ c) univ := by
    intro c S _
    have hsum := sum_P_colours χ S
    have hge : ∀ c' ∈ (univ : Finset (Fin 9)).erase c, t9 S.card ≤ P (colourGraph χ c') S :=
      fun c' _ => turan9 ((hα c').mono (Finset.subset_univ S))
    have h4 : t9 S.card * 8 ≤ ∑ c' ∈ (univ : Finset (Fin 9)).erase c, P (colourGraph χ c') S := by
      calc t9 S.card * 8 = ∑ _c' ∈ (univ : Finset (Fin 9)).erase c, t9 S.card := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _)]
            simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum hge
    have h5 := Finset.add_sum_erase (univ : Finset (Fin 9))
      (fun c' => P (colourGraph χ c') S) (Finset.mem_univ c)
    omega
  obtain ⟨c, hc⟩ : ∃ c, P (colourGraph χ c) univ ≤ 738 := by
    by_contra h
    push Not at h
    have hsum := sum_P_colours (k := 9) χ (univ : Finset (Fin 82))
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have : ∑ _c : Fin 9, 739 ≤ ∑ c : Fin 9, P (colourGraph χ c) univ :=
      Finset.sum_le_sum (fun c _ => h c)
    simp at this; omega
  exact least_colour9 H26' H27' (colourGraph χ c) (hCap c) (hDen c) (hα c) hc

/-- Erdős Problem 617 holds for `r = 9`, given the finite claims `H26` and `H27`. -/
theorem statement_nine_of (H26' : H26) (H27' : H27) : Statement 9 := erdos617_nine_of H26' H27'

end Erdos617.R9
