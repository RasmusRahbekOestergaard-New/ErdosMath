import Erdos617.R9.Table

/-!
# Erdős Problem 617, r = 9: the edge floors

The family `Fam a`: vertex sets of the target colour with the ten-set cap, the colour density,
independence number at most `a` and no nine-clique. Given the ladder (`E2`, `E3`), the floor on
26 vertices (`F26`), the emptiness on 27 vertices (`F27`) and the bridge on 37 vertices (`F37`),
the rows of `Table.lean` hold for these families.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Erdos617.R9

open Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The Turán floor for independence number nine, doubled. -/
def t9 (n : ℕ) : ℕ := (trow9.getD n (some 0)).getD 0

variable (G) in
/-- Colour density: the other eight colours each span at least `t9 |S| / 2` edges in `S`. -/
def Dens (W : Finset V) : Prop := ∀ S ⊆ W, P G S + 8 * t9 S.card ≤ S.card * (S.card - 1)

lemma Dens.mono {W W' : Finset V} (h : Dens G W) (hW : W' ⊆ W) : Dens G W' :=
  fun S hS => h S (hS.trans hW)

variable (G) in
/-- The family of the recursion. -/
def Fam (a : ℕ) (W : Finset V) : Prop :=
  Cap10 G W ∧ Dens G W ∧ AlphaLe G W a ∧ ¬ HasK9 G W

lemma Fam.mono {a : ℕ} {W W' : Finset V} (h : Fam G a W) (hW : W' ⊆ W) : Fam G a W' :=
  ⟨h.1.mono hW, h.2.1.mono hW, h.2.2.1.mono hW, fun hK => h.2.2.2 (hK.mono hW)⟩

lemma getD_of_length_le {l : List (Option ℕ)} {m : ℕ} (h : l.length ≤ m) :
    l.getD m (some 0) = some 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

lemma fam_nn {a : ℕ} {W : Finset V} (hW : Fam G (a + 1) W) {x : V} (hx : x ∈ W) :
    Fam G a (nn G x W) :=
  ⟨hW.1.mono (nn_subset x W), hW.2.1.mono (nn_subset x W), alpha_nn hx hW.2.2.1,
    fun h => hW.2.2.2 (h.mono (nn_subset x W))⟩

lemma fam_acc {a : ℕ} {W : Finset V} (hW : Fam G a W) {x : V} (hx : x ∈ W)
    (hmin : ∀ y ∈ W, dg G x W ≤ dg G y W) : P G (nn G x W) + gain9 (dg G x W) ≤ P G W :=
  accounting9 hx hmin hW.1 hW.2.2.2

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

lemma holds_row1 : Holds G (Fam G 1) row1 := by
  intro W hW
  have hq : Clq G W := clq_of_alpha1 hW.2.2.1
  have hm : W.card ≤ 8 := by
    by_contra h
    obtain ⟨B, hBW, hBc⟩ := Finset.exists_subset_card_eq (s := W) (n := 9) (by omega)
    exact hW.2.2.2 ⟨B, hBW, hBc, hq.mono hBW⟩
  have hP := P_of_clq hq
  have key : ∀ m ≤ 8, row1.getD m (some 0) = some (m * (m - 1)) := by decide
  rw [key _ hm, hP]
  exact le_rfl

section floors

variable (E2 : ∀ W : Finset V, Fam G 2 W → 18 ≤ W.card → False)
  (E3 : ∀ W : Finset V, Fam G 3 W → 28 ≤ W.card → False)
  (F26 : ∀ W : Finset V, Fam G 3 W → W.card = 26 → 242 ≤ P G W)
  (F27 : ∀ W : Finset V, Fam G 3 W → W.card = 27 → False)
  (F37 : ∀ W : Finset V, Fam G 4 W → W.card = 37 → 384 ≤ P G W)

include E2 in
lemma holds_row2 : Holds G (Fam G 2) row2 :=
  step_sound (Fam G 1) (Fam G 2)
    (by decide : rowCheck gain9 row1 row2 (fun m => decide (18 ≤ m)) = true)
    holds_row1 (fun W hW x hx _ => fam_nn hW hx) (fun W hW x hx hmin => fam_acc hW hx hmin)
    (fun W hW he => E2 W hW (by simpa using he))

include E2 E3 in
lemma holds_row3gen : Holds G (Fam G 3) row3gen :=
  step_sound (Fam G 2) (Fam G 3)
    (by decide : rowCheck gain9 row2 row3gen (fun m => decide (28 ≤ m)) = true)
    (holds_row2 E2) (fun W hW x hx _ => fam_nn hW hx) (fun W hW x hx hmin => fam_acc hW hx hmin)
    (fun W hW he => E3 W hW (by simpa using he))

include E2 E3 F26 F27 in
lemma holds_row3 : Holds G (Fam G 3) row3 := by
  intro W hW
  have hg := holds_row3gen E2 E3 W hW
  have key : ∀ m < 83, m ≠ 26 → m ≠ 27 → row3.getD m (some 0) = row3gen.getD m (some 0) := by
    decide
  by_cases h26 : W.card = 26
  · have e : row3.getD 26 (some 0) = some 242 := by decide
    rw [h26, e]; exact F26 W hW h26
  by_cases h27 : W.card = 27
  · exact (F27 W hW h27).elim
  by_cases hm : W.card < 83
  · rw [key _ hm h26 h27]; exact hg
  · rw [getD_of_length_le (by simp [row3]; omega)]; exact Nat.zero_le _

include E2 E3 F26 F27 in
lemma holds_row4gen : Holds G (Fam G 4) row4gen :=
  step_sound (Fam G 3) (Fam G 4)
    (by decide : rowCheck gain9 row3 row4gen (fun _ => false) = true)
    (holds_row3 E2 E3 F26 F27) (fun W hW x hx _ => fam_nn hW hx)
    (fun W hW x hx hmin => fam_acc hW hx hmin) (fun W hW he => by simp at he)

include E2 E3 F26 F27 F37 in
lemma holds_row4 : Holds G (Fam G 4) row4 := by
  intro W hW
  have hg := holds_row4gen E2 E3 F26 F27 W hW
  have key : ∀ m < 83, m ≠ 37 → row4.getD m (some 0) = row4gen.getD m (some 0) := by
    decide
  by_cases h37 : W.card = 37
  · have e : row4.getD 37 (some 0) = some 384 := by decide
    rw [h37, e]; exact F37 W hW h37
  by_cases hm : W.card < 83
  · rw [key _ hm h37]; exact hg
  · rw [getD_of_length_le (by simp [row4]; omega)]; exact Nat.zero_le _

include E2 E3 F26 F27 F37 in
lemma holds_row5 : Holds G (Fam G 5) row5 :=
  step_sound (Fam G 4) (Fam G 5) (by decide : rowCheck gain9 row4 row5 (fun _ => false) = true)
    (holds_row4 E2 E3 F26 F27 F37) (fun W hW x hx _ => fam_nn hW hx)
    (fun W hW x hx hmin => fam_acc hW hx hmin) (fun W hW he => by simp at he)

include E2 E3 F26 F27 F37 in
lemma holds_row6 : Holds G (Fam G 6) row6 :=
  step_sound (Fam G 5) (Fam G 6) (by decide : rowCheck gain9 row5 row6 (fun _ => false) = true)
    (holds_row5 E2 E3 F26 F27 F37) (fun W hW x hx _ => fam_nn hW hx)
    (fun W hW x hx hmin => fam_acc hW hx hmin) (fun W hW he => by simp at he)

include E2 E3 F26 F27 F37 in
lemma holds_row7 : Holds G (Fam G 7) row7 :=
  step_sound (Fam G 6) (Fam G 7) (by decide : rowCheck gain9 row6 row7 (fun _ => false) = true)
    (holds_row6 E2 E3 F26 F27 F37) (fun W hW x hx _ => fam_nn hW hx)
    (fun W hW x hx hmin => fam_acc hW hx hmin) (fun W hW he => by simp at he)

include E2 E3 F26 F27 F37 in
lemma holds_row8 : Holds G (Fam G 8) row8 :=
  step_sound (Fam G 7) (Fam G 8) (by decide : rowCheck gain9 row7 row8 (fun _ => false) = true)
    (holds_row7 E2 E3 F26 F27 F37) (fun W hW x hx _ => fam_nn hW hx)
    (fun W hW x hx hmin => fam_acc hW hx hmin) (fun W hW he => by simp at he)

end floors

end Erdos617.R9
